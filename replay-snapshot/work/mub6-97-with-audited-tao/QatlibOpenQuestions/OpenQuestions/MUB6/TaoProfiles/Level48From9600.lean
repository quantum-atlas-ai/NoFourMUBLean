module

public import QatlibOpenQuestions.OpenQuestions.MUB6.TaoLinearCells
import Lean.Util.CollectAxioms

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace QatlibOpenQuestions.MUB6.TaoPhaseGrid
namespace Profiles48_9600_9984

def cell9600 : QuadraticCell :=
  ⟨48, ![5, 9, 16, 36, 39], ![66, 114, 198, 438, 474], 6544985/10^8, 209692937/10^8⟩
theorem cell9600_ok : cell9600.linearCheck = true ∨ cell9600.check = true :=
  Or.inl (by decide +kernel)

def cell9601 : QuadraticCell :=
  ⟨48, ![5, 9, 16, 37, 37], ![66, 114, 198, 450, 450], 6544985/10^8, 196641443/10^8⟩
theorem cell9601_ok : cell9601.linearCheck = true ∨ cell9601.check = true :=
  Or.inl (by decide +kernel)

def cell9602 : QuadraticCell :=
  ⟨48, ![5, 9, 16, 37, 38], ![66, 114, 198, 450, 462], 6544985/10^8, 209720253/10^8⟩
theorem cell9602_ok : cell9602.linearCheck = true ∨ cell9602.check = true :=
  Or.inl (by decide +kernel)

def cell9603 : QuadraticCell :=
  ⟨48, ![5, 9, 17, 36, 36], ![66, 114, 210, 438, 438], 6544985/10^8, 158667989/10^8⟩
theorem cell9603_ok : cell9603.linearCheck = true ∨ cell9603.check = true :=
  Or.inl (by decide +kernel)

def cell9604 : QuadraticCell :=
  ⟨48, ![5, 9, 17, 36, 37], ![66, 114, 210, 438, 450], 6544985/10^8, 171688793/10^8⟩
theorem cell9604_ok : cell9604.linearCheck = true ∨ cell9604.check = true :=
  Or.inl (by decide +kernel)

def cell9605 : QuadraticCell :=
  ⟨48, ![5, 9, 17, 36, 38], ![66, 114, 210, 438, 462], 6544985/10^8, 184760207/10^8⟩
theorem cell9605_ok : cell9605.linearCheck = true ∨ cell9605.check = true :=
  Or.inl (by decide +kernel)

def cell9606 : QuadraticCell :=
  ⟨48, ![5, 9, 17, 36, 39], ![66, 114, 210, 438, 474], 6544985/10^8, 197670649/10^8⟩
theorem cell9606_ok : cell9606.linearCheck = true ∨ cell9606.check = true :=
  Or.inl (by decide +kernel)

def cell9607 : QuadraticCell :=
  ⟨48, ![5, 9, 17, 37, 37], ![66, 114, 210, 450, 450], 6544985/10^8, 184718050/10^8⟩
theorem cell9607_ok : cell9607.linearCheck = true ∨ cell9607.check = true :=
  Or.inl (by decide +kernel)

def cell9608 : QuadraticCell :=
  ⟨48, ![5, 9, 17, 37, 38], ![66, 114, 210, 450, 462], 6544985/10^8, 197786067/10^8⟩
theorem cell9608_ok : cell9608.linearCheck = true ∨ cell9608.check = true :=
  Or.inl (by decide +kernel)

def cell9609 : QuadraticCell :=
  ⟨48, ![5, 9, 17, 37, 39], ![66, 114, 210, 450, 474], 6544985/10^8, 210682759/10^8⟩
theorem cell9609_ok : cell9609.linearCheck = true ∨ cell9609.check = true :=
  Or.inl (by decide +kernel)

def cell9610 : QuadraticCell :=
  ⟨48, ![5, 9, 17, 38, 38], ![66, 114, 210, 462, 462], 6544985/10^8, 210855648/10^8⟩
theorem cell9610_ok : cell9610.linearCheck = true ∨ cell9610.check = true :=
  Or.inl (by decide +kernel)

def cell9611 : QuadraticCell :=
  ⟨48, ![5, 9, 18, 18, 38], ![66, 114, 222, 222, 462], 6544985/10^8, 216946605/10^8⟩
theorem cell9611_ok : cell9611.linearCheck = true ∨ cell9611.check = true :=
  Or.inr (by decide +kernel)

def cell9612 : QuadraticCell :=
  ⟨48, ![5, 9, 18, 19, 38], ![66, 114, 222, 234, 462], 6544985/10^8, 204236203/10^8⟩
theorem cell9612_ok : cell9612.linearCheck = true ∨ cell9612.check = true :=
  Or.inl (by decide +kernel)

def cell9613 : QuadraticCell :=
  ⟨48, ![5, 9, 18, 19, 39], ![66, 114, 222, 234, 474], 6544985/10^8, 213824943/10^8⟩
theorem cell9613_ok : cell9613.linearCheck = true ∨ cell9613.check = true :=
  Or.inr (by decide +kernel)

def cell9614 : QuadraticCell :=
  ⟨48, ![5, 9, 18, 20, 40], ![66, 114, 222, 246, 486], 6544985/10^8, 211700230/10^8⟩
theorem cell9614_ok : cell9614.linearCheck = true ∨ cell9614.check = true :=
  Or.inl (by decide +kernel)

def cell9615 : QuadraticCell :=
  ⟨48, ![5, 9, 18, 21, 40], ![66, 114, 222, 258, 486], 6544985/10^8, 198674357/10^8⟩
theorem cell9615_ok : cell9615.linearCheck = true ∨ cell9615.check = true :=
  Or.inl (by decide +kernel)

def cell9616 : QuadraticCell :=
  ⟨48, ![5, 9, 18, 21, 41], ![66, 114, 222, 258, 498], 6544985/10^8, 210639365/10^8⟩
theorem cell9616_ok : cell9616.linearCheck = true ∨ cell9616.check = true :=
  Or.inl (by decide +kernel)

def cell9617 : QuadraticCell :=
  ⟨48, ![5, 9, 18, 38, 38], ![66, 114, 222, 462, 462], 6544985/10^8, 199918820/10^8⟩
theorem cell9617_ok : cell9617.linearCheck = true ∨ cell9617.check = true :=
  Or.inl (by decide +kernel)

def cell9618 : QuadraticCell :=
  ⟨48, ![5, 9, 18, 38, 39], ![66, 114, 222, 462, 474], 6544985/10^8, 212740576/10^8⟩
theorem cell9618_ok : cell9618.linearCheck = true ∨ cell9618.check = true :=
  Or.inr (by decide +kernel)

def cell9619 : QuadraticCell :=
  ⟨48, ![5, 9, 19, 19, 38], ![66, 114, 234, 234, 462], 6544985/10^8, 191575650/10^8⟩
theorem cell9619_ok : cell9619.linearCheck = true ∨ cell9619.check = true :=
  Or.inl (by decide +kernel)

def cell9620 : QuadraticCell :=
  ⟨48, ![5, 9, 19, 19, 39], ![66, 114, 234, 234, 474], 6544985/10^8, 201031218/10^8⟩
theorem cell9620_ok : cell9620.linearCheck = true ∨ cell9620.check = true :=
  Or.inl (by decide +kernel)

def cell9621 : QuadraticCell :=
  ⟨48, ![5, 9, 19, 19, 40], ![66, 114, 234, 234, 486], 6544985/10^8, 211890964/10^8⟩
theorem cell9621_ok : cell9621.linearCheck = true ∨ cell9621.check = true :=
  Or.inl (by decide +kernel)

def cell9622 : QuadraticCell :=
  ⟨48, ![5, 9, 19, 20, 40], ![66, 114, 234, 246, 486], 6544985/10^8, 198827948/10^8⟩
theorem cell9622_ok : cell9622.linearCheck = true ∨ cell9622.check = true :=
  Or.inl (by decide +kernel)

def cell9623 : QuadraticCell :=
  ⟨48, ![5, 9, 19, 20, 41], ![66, 114, 234, 246, 498], 6544985/10^8, 210703129/10^8⟩
theorem cell9623_ok : cell9623.linearCheck = true ∨ cell9623.check = true :=
  Or.inl (by decide +kernel)

def cell9624 : QuadraticCell :=
  ⟨48, ![5, 9, 19, 21, 40], ![66, 114, 234, 258, 486], 6544985/10^8, 185789156/10^8⟩
theorem cell9624_ok : cell9624.linearCheck = true ∨ cell9624.check = true :=
  Or.inl (by decide +kernel)

def cell9625 : QuadraticCell :=
  ⟨48, ![5, 9, 19, 21, 41], ![66, 114, 234, 258, 498], 6544985/10^8, 197698021/10^8⟩
theorem cell9625_ok : cell9625.linearCheck = true ∨ cell9625.check = true :=
  Or.inl (by decide +kernel)

def cell9626 : QuadraticCell :=
  ⟨48, ![5, 9, 19, 38, 38], ![66, 114, 234, 462, 462], 6544985/10^8, 190364588/10^8⟩
theorem cell9626_ok : cell9626.linearCheck = true ∨ cell9626.check = true :=
  Or.inl (by decide +kernel)

def cell9627 : QuadraticCell :=
  ⟨48, ![5, 9, 19, 38, 39], ![66, 114, 234, 462, 474], 6544985/10^8, 203059931/10^8⟩
theorem cell9627_ok : cell9627.linearCheck = true ∨ cell9627.check = true :=
  Or.inl (by decide +kernel)

def cell9628 : QuadraticCell :=
  ⟨48, ![5, 9, 19, 39, 39], ![66, 114, 234, 474, 474], 6544985/10^8, 215801298/10^8⟩
theorem cell9628_ok : cell9628.linearCheck = true ∨ cell9628.check = true :=
  Or.inr (by decide +kernel)

def cell9629 : QuadraticCell :=
  ⟨48, ![5, 9, 20, 38, 38], ![66, 114, 246, 462, 462], 6544985/10^8, 182585134/10^8⟩
theorem cell9629_ok : cell9629.linearCheck = true ∨ cell9629.check = true :=
  Or.inl (by decide +kernel)

def cell9630 : QuadraticCell :=
  ⟨48, ![5, 9, 20, 38, 39], ![66, 114, 246, 462, 474], 6544985/10^8, 195091006/10^8⟩
theorem cell9630_ok : cell9630.linearCheck = true ∨ cell9630.check = true :=
  Or.inl (by decide +kernel)

def cell9631 : QuadraticCell :=
  ⟨48, ![5, 9, 20, 39, 39], ![66, 114, 246, 474, 474], 6544985/10^8, 207667704/10^8⟩
theorem cell9631_ok : cell9631.linearCheck = true ∨ cell9631.check = true :=
  Or.inl (by decide +kernel)

def cell9632 : QuadraticCell :=
  ⟨48, ![5, 9, 21, 38, 38], ![66, 114, 258, 462, 462], 6544985/10^8, 176955198/10^8⟩
theorem cell9632_ok : cell9632.linearCheck = true ∨ cell9632.check = true :=
  Or.inl (by decide +kernel)

def cell9633 : QuadraticCell :=
  ⟨48, ![5, 9, 21, 38, 39], ![66, 114, 258, 462, 474], 6544985/10^8, 189193910/10^8⟩
theorem cell9633_ok : cell9633.linearCheck = true ∨ cell9633.check = true :=
  Or.inl (by decide +kernel)

def cell9634 : QuadraticCell :=
  ⟨48, ![5, 9, 21, 39, 39], ![66, 114, 258, 474, 474], 6544985/10^8, 201538420/10^8⟩
theorem cell9634_ok : cell9634.linearCheck = true ∨ cell9634.check = true :=
  Or.inl (by decide +kernel)

def cell9635 : QuadraticCell :=
  ⟨48, ![5, 10, 16, 16, 26], ![66, 126, 198, 198, 318], 6544985/10^8, 298370152/10^8⟩
theorem cell9635_ok : cell9635.linearCheck = true ∨ cell9635.check = true :=
  Or.inl (by decide +kernel)

def cell9636 : QuadraticCell :=
  ⟨48, ![5, 10, 16, 16, 27], ![66, 126, 198, 198, 330], 6544985/10^8, 286143368/10^8⟩
theorem cell9636_ok : cell9636.linearCheck = true ∨ cell9636.check = true :=
  Or.inl (by decide +kernel)

def cell9637 : QuadraticCell :=
  ⟨48, ![5, 10, 16, 16, 28], ![66, 126, 198, 198, 342], 6544985/10^8, 274750349/10^8⟩
theorem cell9637_ok : cell9637.linearCheck = true ∨ cell9637.check = true :=
  Or.inr (by decide +kernel)

def cell9638 : QuadraticCell :=
  ⟨48, ![5, 10, 16, 17, 26], ![66, 126, 198, 210, 318], 6544985/10^8, 290994829/10^8⟩
theorem cell9638_ok : cell9638.linearCheck = true ∨ cell9638.check = true :=
  Or.inl (by decide +kernel)

def cell9639 : QuadraticCell :=
  ⟨48, ![5, 10, 16, 17, 27], ![66, 126, 198, 210, 330], 6544985/10^8, 278603372/10^8⟩
theorem cell9639_ok : cell9639.linearCheck = true ∨ cell9639.check = true :=
  Or.inl (by decide +kernel)

def cell9640 : QuadraticCell :=
  ⟨48, ![5, 10, 17, 17, 26], ![66, 126, 210, 210, 318], 6544985/10^8, 284030700/10^8⟩
theorem cell9640_ok : cell9640.linearCheck = true ∨ cell9640.check = true :=
  Or.inl (by decide +kernel)

def cell9641 : QuadraticCell :=
  ⟨48, ![5, 10, 17, 17, 27], ![66, 126, 210, 210, 330], 6544985/10^8, 271484542/10^8⟩
theorem cell9641_ok : cell9641.linearCheck = true ∨ cell9641.check = true :=
  Or.inr (by decide +kernel)

def cell9642 : QuadraticCell :=
  ⟨48, ![5, 10, 32, 32, 42], ![66, 126, 390, 390, 510], 6544985/10^8, 198801382/10^8⟩
theorem cell9642_ok : cell9642.linearCheck = true ∨ cell9642.check = true :=
  Or.inl (by decide +kernel)

def cell9643 : QuadraticCell :=
  ⟨48, ![5, 10, 32, 33, 42], ![66, 126, 390, 402, 510], 6544985/10^8, 211876994/10^8⟩
theorem cell9643_ok : cell9643.linearCheck = true ∨ cell9643.check = true :=
  Or.inl (by decide +kernel)

def cell9644 : QuadraticCell :=
  ⟨48, ![5, 11, 16, 16, 26], ![66, 138, 198, 198, 318], 6544985/10^8, 300835945/10^8⟩
theorem cell9644_ok : cell9644.linearCheck = true ∨ cell9644.check = true :=
  Or.inl (by decide +kernel)

def cell9645 : QuadraticCell :=
  ⟨48, ![5, 11, 16, 16, 27], ![66, 138, 198, 198, 330], 6544985/10^8, 288417133/10^8⟩
theorem cell9645_ok : cell9645.linearCheck = true ∨ cell9645.check = true :=
  Or.inl (by decide +kernel)

def cell9646 : QuadraticCell :=
  ⟨48, ![5, 11, 16, 16, 28], ![66, 138, 198, 198, 342], 6544985/10^8, 276741483/10^8⟩
theorem cell9646_ok : cell9646.linearCheck = true ∨ cell9646.check = true :=
  Or.inr (by decide +kernel)

def cell9647 : QuadraticCell :=
  ⟨48, ![5, 11, 16, 17, 26], ![66, 138, 198, 210, 318], 6544985/10^8, 293934490/10^8⟩
theorem cell9647_ok : cell9647.linearCheck = true ∨ cell9647.check = true :=
  Or.inl (by decide +kernel)

def cell9648 : QuadraticCell :=
  ⟨48, ![5, 11, 16, 17, 27], ![66, 138, 198, 210, 330], 6544985/10^8, 281368496/10^8⟩
theorem cell9648_ok : cell9648.linearCheck = true ∨ cell9648.check = true :=
  Or.inl (by decide +kernel)

def cell9649 : QuadraticCell :=
  ⟨48, ![5, 11, 16, 17, 28], ![66, 138, 198, 210, 342], 6544985/10^8, 269470412/10^8⟩
theorem cell9649_ok : cell9649.linearCheck = true ∨ cell9649.check = true :=
  Or.inr (by decide +kernel)

def cell9650 : QuadraticCell :=
  ⟨48, ![5, 11, 17, 17, 26], ![66, 138, 210, 210, 318], 6544985/10^8, 287462883/10^8⟩
theorem cell9650_ok : cell9650.linearCheck = true ∨ cell9650.check = true :=
  Or.inl (by decide +kernel)

def cell9651 : QuadraticCell :=
  ⟨48, ![5, 11, 17, 17, 27], ![66, 138, 210, 210, 330], 6544985/10^8, 274762123/10^8⟩
theorem cell9651_ok : cell9651.linearCheck = true ∨ cell9651.check = true :=
  Or.inr (by decide +kernel)

def cell9652 : QuadraticCell :=
  ⟨48, ![5, 11, 32, 32, 42], ![66, 138, 390, 390, 510], 6544985/10^8, 186306033/10^8⟩
theorem cell9652_ok : cell9652.linearCheck = true ∨ cell9652.check = true :=
  Or.inl (by decide +kernel)

def cell9653 : QuadraticCell :=
  ⟨48, ![5, 11, 32, 33, 42], ![66, 138, 390, 402, 510], 6544985/10^8, 199372174/10^8⟩
theorem cell9653_ok : cell9653.linearCheck = true ∨ cell9653.check = true :=
  Or.inl (by decide +kernel)

def cell9654 : QuadraticCell :=
  ⟨48, ![5, 11, 33, 33, 42], ![66, 138, 402, 402, 510], 6544985/10^8, 212440098/10^8⟩
theorem cell9654_ok : cell9654.linearCheck = true ∨ cell9654.check = true :=
  Or.inr (by decide +kernel)

def cell9655 : QuadraticCell :=
  ⟨48, ![5, 12, 32, 32, 42], ![66, 150, 390, 390, 510], 6544985/10^8, 174568507/10^8⟩
theorem cell9655_ok : cell9655.linearCheck = true ∨ cell9655.check = true :=
  Or.inl (by decide +kernel)

def cell9656 : QuadraticCell :=
  ⟨48, ![5, 12, 32, 33, 42], ![66, 150, 390, 402, 510], 6544985/10^8, 187609523/10^8⟩
theorem cell9656_ok : cell9656.linearCheck = true ∨ cell9656.check = true :=
  Or.inl (by decide +kernel)

def cell9657 : QuadraticCell :=
  ⟨48, ![5, 12, 33, 33, 42], ![66, 150, 402, 402, 510], 6544985/10^8, 200655695/10^8⟩
theorem cell9657_ok : cell9657.linearCheck = true ∨ cell9657.check = true :=
  Or.inl (by decide +kernel)

def cell9658 : QuadraticCell :=
  ⟨48, ![5, 13, 32, 32, 42], ![66, 162, 390, 390, 510], 6544985/10^8, 163972993/10^8⟩
theorem cell9658_ok : cell9658.linearCheck = true ∨ cell9658.check = true :=
  Or.inl (by decide +kernel)

def cell9659 : QuadraticCell :=
  ⟨48, ![5, 13, 32, 33, 42], ![66, 162, 390, 402, 510], 6544985/10^8, 176957490/10^8⟩
theorem cell9659_ok : cell9659.linearCheck = true ∨ cell9659.check = true :=
  Or.inl (by decide +kernel)

def cell9660 : QuadraticCell :=
  ⟨48, ![5, 13, 33, 33, 42], ![66, 162, 402, 402, 510], 6544985/10^8, 189955177/10^8⟩
theorem cell9660_ok : cell9660.linearCheck = true ∨ cell9660.check = true :=
  Or.inl (by decide +kernel)

def cell9661 : QuadraticCell :=
  ⟨48, ![5, 22, 34, 34, 40], ![66, 270, 414, 414, 486], 6544985/10^8, 215293130/10^8⟩
theorem cell9661_ok : cell9661.linearCheck = true ∨ cell9661.check = true :=
  Or.inr (by decide +kernel)

def cell9662 : QuadraticCell :=
  ⟨48, ![5, 22, 34, 34, 41], ![66, 270, 414, 414, 498], 6544985/10^8, 213022117/10^8⟩
theorem cell9662_ok : cell9662.linearCheck = true ∨ cell9662.check = true :=
  Or.inr (by decide +kernel)

def cell9663 : QuadraticCell :=
  ⟨48, ![5, 22, 34, 35, 40], ![66, 270, 414, 426, 486], 6544985/10^8, 222740009/10^8⟩
theorem cell9663_ok : cell9663.linearCheck = true ∨ cell9663.check = true :=
  Or.inr (by decide +kernel)

def cell9664 : QuadraticCell :=
  ⟨48, ![5, 22, 34, 35, 41], ![66, 270, 414, 426, 498], 6544985/10^8, 221093595/10^8⟩
theorem cell9664_ok : cell9664.linearCheck = true ∨ cell9664.check = true :=
  Or.inr (by decide +kernel)

def cell9665 : QuadraticCell :=
  ⟨48, ![5, 25, 35, 36, 40], ![66, 306, 426, 438, 486], 6544985/10^8, 270986728/10^8⟩
theorem cell9665_ok : cell9665.linearCheck = true ∨ cell9665.check = true :=
  Or.inr (by decide +kernel)

def cell9666 : QuadraticCell :=
  ⟨48, ![5, 25, 35, 37, 40], ![66, 306, 426, 450, 486], 6544985/10^8, 276114030/10^8⟩
theorem cell9666_ok : cell9666.linearCheck = true ∨ cell9666.check = true :=
  Or.inr (by decide +kernel)

def cell9667 : QuadraticCell :=
  ⟨48, ![5, 25, 35, 37, 41], ![66, 306, 426, 450, 498], 6544985/10^8, 275130239/10^8⟩
theorem cell9667_ok : cell9667.linearCheck = true ∨ cell9667.check = true :=
  Or.inr (by decide +kernel)

def cell9668 : QuadraticCell :=
  ⟨48, ![5, 26, 26, 32, 32], ![66, 318, 318, 390, 390], 6544985/10^8, 205246738/10^8⟩
theorem cell9668_ok : cell9668.linearCheck = true ∨ cell9668.check = true :=
  Or.inl (by decide +kernel)

def cell9669 : QuadraticCell :=
  ⟨48, ![5, 26, 26, 32, 33], ![66, 318, 318, 390, 402], 6544985/10^8, 203949439/10^8⟩
theorem cell9669_ok : cell9669.linearCheck = true ∨ cell9669.check = true :=
  Or.inl (by decide +kernel)

def cell9670 : QuadraticCell :=
  ⟨48, ![5, 26, 26, 33, 33], ![66, 318, 318, 402, 402], 6544985/10^8, 203486436/10^8⟩
theorem cell9670_ok : cell9670.linearCheck = true ∨ cell9670.check = true :=
  Or.inl (by decide +kernel)

def cell9671 : QuadraticCell :=
  ⟨48, ![5, 26, 27, 32, 32], ![66, 318, 330, 390, 390], 6544985/10^8, 213460078/10^8⟩
theorem cell9671_ok : cell9671.linearCheck = true ∨ cell9671.check = true :=
  Or.inr (by decide +kernel)

def cell9672 : QuadraticCell :=
  ⟨48, ![5, 26, 27, 32, 33], ![66, 318, 330, 390, 402], 6544985/10^8, 212782356/10^8⟩
theorem cell9672_ok : cell9672.linearCheck = true ∨ cell9672.check = true :=
  Or.inr (by decide +kernel)

def cell9673 : QuadraticCell :=
  ⟨48, ![5, 26, 27, 33, 33], ![66, 318, 330, 402, 402], 6544985/10^8, 212907639/10^8⟩
theorem cell9673_ok : cell9673.linearCheck = true ∨ cell9673.check = true :=
  Or.inr (by decide +kernel)

def cell9674 : QuadraticCell :=
  ⟨48, ![5, 27, 27, 32, 32], ![66, 330, 330, 390, 390], 6544985/10^8, 222140477/10^8⟩
theorem cell9674_ok : cell9674.linearCheck = true ∨ cell9674.check = true :=
  Or.inr (by decide +kernel)

def cell9675 : QuadraticCell :=
  ⟨48, ![5, 27, 27, 32, 33], ![66, 330, 330, 390, 402], 6544985/10^8, 222034893/10^8⟩
theorem cell9675_ok : cell9675.linearCheck = true ∨ cell9675.check = true :=
  Or.inr (by decide +kernel)

def cell9676 : QuadraticCell :=
  ⟨48, ![5, 27, 27, 33, 33], ![66, 330, 330, 402, 402], 6544985/10^8, 222698903/10^8⟩
theorem cell9676_ok : cell9676.linearCheck = true ∨ cell9676.check = true :=
  Or.inr (by decide +kernel)

def cell9677 : QuadraticCell :=
  ⟨48, ![6, 6, 6, 22, 22], ![78, 78, 78, 270, 270], 6544985/10^8, 283424308/10^8⟩
theorem cell9677_ok : cell9677.linearCheck = true ∨ cell9677.check = true :=
  Or.inl (by decide +kernel)

def cell9678 : QuadraticCell :=
  ⟨48, ![6, 6, 6, 22, 23], ![78, 78, 78, 270, 282], 6544985/10^8, 270723248/10^8⟩
theorem cell9678_ok : cell9678.linearCheck = true ∨ cell9678.check = true :=
  Or.inr (by decide +kernel)

def cell9679 : QuadraticCell :=
  ⟨48, ![6, 6, 6, 24, 25], ![78, 78, 78, 294, 306], 6544985/10^8, 223134838/10^8⟩
theorem cell9679_ok : cell9679.linearCheck = true ∨ cell9679.check = true :=
  Or.inr (by decide +kernel)

def cell9680 : QuadraticCell :=
  ⟨48, ![6, 6, 6, 25, 25], ![78, 78, 78, 306, 306], 6544985/10^8, 212431019/10^8⟩
theorem cell9680_ok : cell9680.linearCheck = true ∨ cell9680.check = true :=
  Or.inr (by decide +kernel)

def cell9681 : QuadraticCell :=
  ⟨48, ![6, 6, 7, 22, 22], ![78, 78, 90, 270, 270], 6544985/10^8, 287409609/10^8⟩
theorem cell9681_ok : cell9681.linearCheck = true ∨ cell9681.check = true :=
  Or.inl (by decide +kernel)

def cell9682 : QuadraticCell :=
  ⟨48, ![6, 6, 7, 22, 23], ![78, 78, 90, 270, 282], 6544985/10^8, 274581353/10^8⟩
theorem cell9682_ok : cell9682.linearCheck = true ∨ cell9682.check = true :=
  Or.inr (by decide +kernel)

def cell9683 : QuadraticCell :=
  ⟨48, ![6, 6, 7, 25, 25], ![78, 78, 90, 306, 306], 6544985/10^8, 214846649/10^8⟩
theorem cell9683_ok : cell9683.linearCheck = true ∨ cell9683.check = true :=
  Or.inr (by decide +kernel)

def cell9684 : QuadraticCell :=
  ⟨48, ![6, 6, 8, 22, 22], ![78, 78, 102, 270, 270], 6544985/10^8, 290297204/10^8⟩
theorem cell9684_ok : cell9684.linearCheck = true ∨ cell9684.check = true :=
  Or.inl (by decide +kernel)

def cell9685 : QuadraticCell :=
  ⟨48, ![6, 6, 8, 22, 23], ![78, 78, 102, 270, 282], 6544985/10^8, 277366448/10^8⟩
theorem cell9685_ok : cell9685.linearCheck = true ∨ cell9685.check = true :=
  Or.inr (by decide +kernel)

def cell9686 : QuadraticCell :=
  ⟨48, ![6, 6, 9, 22, 22], ![78, 78, 114, 270, 270], 6544985/10^8, 292070787/10^8⟩
theorem cell9686_ok : cell9686.linearCheck = true ∨ cell9686.check = true :=
  Or.inl (by decide +kernel)

def cell9687 : QuadraticCell :=
  ⟨48, ![6, 6, 9, 22, 23], ![78, 78, 114, 270, 282], 6544985/10^8, 279063533/10^8⟩
theorem cell9687_ok : cell9687.linearCheck = true ∨ cell9687.check = true :=
  Or.inl (by decide +kernel)

def cell9688 : QuadraticCell :=
  ⟨48, ![6, 6, 10, 22, 22], ![78, 78, 126, 270, 270], 6544985/10^8, 292720420/10^8⟩
theorem cell9688_ok : cell9688.linearCheck = true ∨ cell9688.check = true :=
  Or.inl (by decide +kernel)

def cell9689 : QuadraticCell :=
  ⟨48, ![6, 6, 10, 22, 23], ![78, 78, 126, 270, 282], 6544985/10^8, 279663526/10^8⟩
theorem cell9689_ok : cell9689.linearCheck = true ∨ cell9689.check = true :=
  Or.inl (by decide +kernel)

def cell9690 : QuadraticCell :=
  ⟨48, ![6, 6, 11, 22, 22], ![78, 78, 138, 270, 270], 6544985/10^8, 292242477/10^8⟩
theorem cell9690_ok : cell9690.linearCheck = true ∨ cell9690.check = true :=
  Or.inl (by decide +kernel)

def cell9691 : QuadraticCell :=
  ⟨48, ![6, 6, 11, 22, 23], ![78, 78, 138, 270, 282], 6544985/10^8, 279163230/10^8⟩
theorem cell9691_ok : cell9691.linearCheck = true ∨ cell9691.check = true :=
  Or.inl (by decide +kernel)

def cell9692 : QuadraticCell :=
  ⟨48, ![6, 6, 12, 22, 22], ![78, 78, 150, 270, 270], 6544985/10^8, 290639626/10^8⟩
theorem cell9692_ok : cell9692.linearCheck = true ∨ cell9692.check = true :=
  Or.inl (by decide +kernel)

def cell9693 : QuadraticCell :=
  ⟨48, ![6, 6, 12, 22, 23], ![78, 78, 150, 270, 282], 6544985/10^8, 277565312/10^8⟩
theorem cell9693_ok : cell9693.linearCheck = true ∨ cell9693.check = true :=
  Or.inr (by decide +kernel)

def cell9694 : QuadraticCell :=
  ⟨48, ![6, 6, 13, 22, 22], ![78, 78, 162, 270, 270], 6544985/10^8, 287920839/10^8⟩
theorem cell9694_ok : cell9694.linearCheck = true ∨ cell9694.check = true :=
  Or.inl (by decide +kernel)

def cell9695 : QuadraticCell :=
  ⟨48, ![6, 6, 13, 22, 23], ![78, 78, 162, 270, 282], 6544985/10^8, 274878317/10^8⟩
theorem cell9695_ok : cell9695.linearCheck = true ∨ cell9695.check = true :=
  Or.inr (by decide +kernel)

def cell9696 : QuadraticCell :=
  ⟨48, ![6, 6, 14, 34, 36], ![78, 78, 174, 414, 438], 6544985/10^8, 192627891/10^8⟩
theorem cell9696_ok : cell9696.linearCheck = true ∨ cell9696.check = true :=
  Or.inl (by decide +kernel)

def cell9697 : QuadraticCell :=
  ⟨48, ![6, 6, 14, 34, 37], ![78, 78, 174, 414, 450], 6544985/10^8, 205625280/10^8⟩
theorem cell9697_ok : cell9697.linearCheck = true ∨ cell9697.check = true :=
  Or.inl (by decide +kernel)

def cell9698 : QuadraticCell :=
  ⟨48, ![6, 6, 14, 35, 36], ![78, 78, 174, 426, 438], 6544985/10^8, 204840008/10^8⟩
theorem cell9698_ok : cell9698.linearCheck = true ∨ cell9698.check = true :=
  Or.inl (by decide +kernel)

def cell9699 : QuadraticCell :=
  ⟨48, ![6, 6, 14, 38, 39], ![78, 78, 174, 462, 474], 6544985/10^8, 282687584/10^8⟩
theorem cell9699_ok : cell9699.linearCheck = true ∨ cell9699.check = true :=
  Or.inl (by decide +kernel)

def cell9700 : QuadraticCell :=
  ⟨48, ![6, 6, 14, 39, 39], ![78, 78, 174, 474, 474], 6544985/10^8, 295574225/10^8⟩
theorem cell9700_ok : cell9700.linearCheck = true ∨ cell9700.check = true :=
  Or.inl (by decide +kernel)

def cell9701 : QuadraticCell :=
  ⟨48, ![6, 6, 15, 34, 36], ![78, 78, 186, 414, 438], 6544985/10^8, 179694810/10^8⟩
theorem cell9701_ok : cell9701.linearCheck = true ∨ cell9701.check = true :=
  Or.inl (by decide +kernel)

def cell9702 : QuadraticCell :=
  ⟨48, ![6, 6, 15, 34, 37], ![78, 78, 186, 414, 450], 6544985/10^8, 192706852/10^8⟩
theorem cell9702_ok : cell9702.linearCheck = true ∨ cell9702.check = true :=
  Or.inl (by decide +kernel)

def cell9703 : QuadraticCell :=
  ⟨48, ![6, 6, 15, 34, 38], ![78, 78, 186, 414, 462], 6544985/10^8, 205781213/10^8⟩
theorem cell9703_ok : cell9703.linearCheck = true ∨ cell9703.check = true :=
  Or.inl (by decide +kernel)

def cell9704 : QuadraticCell :=
  ⟨48, ![6, 6, 15, 35, 36], ![78, 78, 186, 426, 438], 6544985/10^8, 191957783/10^8⟩
theorem cell9704_ok : cell9704.linearCheck = true ∨ cell9704.check = true :=
  Or.inl (by decide +kernel)

def cell9705 : QuadraticCell :=
  ⟨48, ![6, 6, 15, 35, 37], ![78, 78, 186, 426, 450], 6544985/10^8, 204997663/10^8⟩
theorem cell9705_ok : cell9705.linearCheck = true ∨ cell9705.check = true :=
  Or.inl (by decide +kernel)

def cell9706 : QuadraticCell :=
  ⟨48, ![6, 6, 15, 36, 36], ![78, 78, 186, 438, 438], 6544985/10^8, 204762785/10^8⟩
theorem cell9706_ok : cell9706.linearCheck = true ∨ cell9706.check = true :=
  Or.inl (by decide +kernel)

def cell9707 : QuadraticCell :=
  ⟨48, ![6, 6, 15, 39, 39], ![78, 78, 186, 474, 474], 6544985/10^8, 282687584/10^8⟩
theorem cell9707_ok : cell9707.linearCheck = true ∨ cell9707.check = true :=
  Or.inl (by decide +kernel)

def cell9708 : QuadraticCell :=
  ⟨48, ![6, 6, 16, 34, 38], ![78, 78, 198, 414, 462], 6544985/10^8, 193289972/10^8⟩
theorem cell9708_ok : cell9708.linearCheck = true ∨ cell9708.check = true :=
  Or.inl (by decide +kernel)

def cell9709 : QuadraticCell :=
  ⟨48, ![6, 6, 16, 34, 39], ![78, 78, 198, 414, 474], 6544985/10^8, 206171866/10^8⟩
theorem cell9709_ok : cell9709.linearCheck = true ∨ cell9709.check = true :=
  Or.inl (by decide +kernel)

def cell9710 : QuadraticCell :=
  ⟨48, ![6, 6, 16, 35, 38], ![78, 78, 198, 426, 462], 6544985/10^8, 205654543/10^8⟩
theorem cell9710_ok : cell9710.linearCheck = true ∨ cell9710.check = true :=
  Or.inl (by decide +kernel)

def cell9711 : QuadraticCell :=
  ⟨48, ![6, 6, 16, 36, 36], ![78, 78, 198, 438, 438], 6544985/10^8, 192410387/10^8⟩
theorem cell9711_ok : cell9711.linearCheck = true ∨ cell9711.check = true :=
  Or.inl (by decide +kernel)

def cell9712 : QuadraticCell :=
  ⟨48, ![6, 6, 16, 36, 37], ![78, 78, 198, 438, 450], 6544985/10^8, 205477808/10^8⟩
theorem cell9712_ok : cell9712.linearCheck = true ∨ cell9712.check = true :=
  Or.inl (by decide +kernel)

def cell9713 : QuadraticCell :=
  ⟨48, ![6, 6, 16, 38, 41], ![78, 78, 198, 462, 498], 6544985/10^8, 281673616/10^8⟩
theorem cell9713_ok : cell9713.linearCheck = true ∨ cell9713.check = true :=
  Or.inl (by decide +kernel)

def cell9714 : QuadraticCell :=
  ⟨48, ![6, 6, 16, 39, 40], ![78, 78, 198, 474, 486], 6544985/10^8, 282687584/10^8⟩
theorem cell9714_ok : cell9714.linearCheck = true ∨ cell9714.check = true :=
  Or.inl (by decide +kernel)

def cell9715 : QuadraticCell :=
  ⟨48, ![6, 6, 16, 39, 41], ![78, 78, 198, 474, 498], 6544985/10^8, 294584824/10^8⟩
theorem cell9715_ok : cell9715.linearCheck = true ∨ cell9715.check = true :=
  Or.inl (by decide +kernel)

def cell9716 : QuadraticCell :=
  ⟨48, ![6, 6, 16, 40, 40], ![78, 78, 198, 486, 486], 6544985/10^8, 295182107/10^8⟩
theorem cell9716_ok : cell9716.linearCheck = true ∨ cell9716.check = true :=
  Or.inl (by decide +kernel)

def cell9717 : QuadraticCell :=
  ⟨48, ![6, 6, 16, 40, 41], ![78, 78, 198, 486, 498], 6544985/10^8, 307147688/10^8⟩
theorem cell9717_ok : cell9717.linearCheck = true ∨ cell9717.check = true :=
  Or.inl (by decide +kernel)

def cell9718 : QuadraticCell :=
  ⟨48, ![6, 6, 16, 41, 41], ![78, 78, 198, 498, 498], 6544985/10^8, 319200774/10^8⟩
theorem cell9718_ok : cell9718.linearCheck = true ∨ cell9718.check = true :=
  Or.inl (by decide +kernel)

def cell9719 : QuadraticCell :=
  ⟨48, ![6, 6, 17, 34, 38], ![78, 78, 210, 414, 462], 6544985/10^8, 181553354/10^8⟩
theorem cell9719_ok : cell9719.linearCheck = true ∨ cell9719.check = true :=
  Or.inl (by decide +kernel)

def cell9720 : QuadraticCell :=
  ⟨48, ![6, 6, 17, 34, 39], ![78, 78, 210, 414, 474], 6544985/10^8, 194362805/10^8⟩
theorem cell9720_ok : cell9720.linearCheck = true ∨ cell9720.check = true :=
  Or.inl (by decide +kernel)

def cell9721 : QuadraticCell :=
  ⟨48, ![6, 6, 17, 35, 38], ![78, 78, 210, 426, 462], 6544985/10^8, 194042320/10^8⟩
theorem cell9721_ok : cell9721.linearCheck = true ∨ cell9721.check = true :=
  Or.inl (by decide +kernel)

def cell9722 : QuadraticCell :=
  ⟨48, ![6, 6, 17, 35, 39], ![78, 78, 210, 426, 474], 6544985/10^8, 206794731/10^8⟩
theorem cell9722_ok : cell9722.linearCheck = true ∨ cell9722.check = true :=
  Or.inl (by decide +kernel)

def cell9723 : QuadraticCell :=
  ⟨48, ![6, 6, 17, 36, 36], ![78, 78, 210, 438, 438], 6544985/10^8, 180890612/10^8⟩
theorem cell9723_ok : cell9723.linearCheck = true ∨ cell9723.check = true :=
  Or.inl (by decide +kernel)

def cell9724 : QuadraticCell :=
  ⟨48, ![6, 6, 17, 36, 37], ![78, 78, 210, 438, 450], 6544985/10^8, 193970171/10^8⟩
theorem cell9724_ok : cell9724.linearCheck = true ∨ cell9724.check = true :=
  Or.inl (by decide +kernel)

def cell9725 : QuadraticCell :=
  ⟨48, ![6, 6, 17, 36, 38], ![78, 78, 210, 438, 462], 6544985/10^8, 206964742/10^8⟩
theorem cell9725_ok : cell9725.linearCheck = true ∨ cell9725.check = true :=
  Or.inl (by decide +kernel)

def cell9726 : QuadraticCell :=
  ⟨48, ![6, 6, 17, 37, 37], ![78, 78, 210, 450, 450], 6544985/10^8, 207049865/10^8⟩
theorem cell9726_ok : cell9726.linearCheck = true ∨ cell9726.check = true :=
  Or.inl (by decide +kernel)

def cell9727 : QuadraticCell :=
  ⟨48, ![6, 6, 17, 39, 41], ![78, 78, 210, 474, 498], 6544985/10^8, 282687584/10^8⟩
theorem cell9727_ok : cell9727.linearCheck = true ∨ cell9727.check = true :=
  Or.inl (by decide +kernel)

def cell9728 : QuadraticCell :=
  ⟨48, ![6, 6, 17, 40, 40], ![78, 78, 210, 486, 486], 6544985/10^8, 283315117/10^8⟩
theorem cell9728_ok : cell9728.linearCheck = true ∨ cell9728.check = true :=
  Or.inl (by decide +kernel)

def cell9729 : QuadraticCell :=
  ⟨48, ![6, 6, 17, 40, 41], ![78, 78, 210, 486, 498], 6544985/10^8, 295182107/10^8⟩
theorem cell9729_ok : cell9729.linearCheck = true ∨ cell9729.check = true :=
  Or.inl (by decide +kernel)

def cell9730 : QuadraticCell :=
  ⟨48, ![6, 6, 17, 41, 41], ![78, 78, 210, 498, 498], 6544985/10^8, 307147688/10^8⟩
theorem cell9730_ok : cell9730.linearCheck = true ∨ cell9730.check = true :=
  Or.inl (by decide +kernel)

def cell9731 : QuadraticCell :=
  ⟨48, ![6, 6, 18, 36, 38], ![78, 78, 222, 438, 462], 6544985/10^8, 196584564/10^8⟩
theorem cell9731_ok : cell9731.linearCheck = true ∨ cell9731.check = true :=
  Or.inl (by decide +kernel)

def cell9732 : QuadraticCell :=
  ⟨48, ![6, 6, 18, 36, 39], ![78, 78, 222, 438, 474], 6544985/10^8, 209182048/10^8⟩
theorem cell9732_ok : cell9732.linearCheck = true ∨ cell9732.check = true :=
  Or.inl (by decide +kernel)

def cell9733 : QuadraticCell :=
  ⟨48, ![6, 6, 18, 37, 38], ![78, 78, 222, 450, 462], 6544985/10^8, 209662820/10^8⟩
theorem cell9733_ok : cell9733.linearCheck = true ∨ cell9733.check = true :=
  Or.inl (by decide +kernel)

def cell9734 : QuadraticCell :=
  ⟨48, ![6, 6, 18, 40, 41], ![78, 78, 222, 486, 498], 6544985/10^8, 284153185/10^8⟩
theorem cell9734_ok : cell9734.linearCheck = true ∨ cell9734.check = true :=
  Or.inl (by decide +kernel)

def cell9735 : QuadraticCell :=
  ⟨48, ![6, 6, 18, 41, 41], ![78, 78, 222, 498, 498], 6544985/10^8, 295991521/10^8⟩
theorem cell9735_ok : cell9735.linearCheck = true ∨ cell9735.check = true :=
  Or.inl (by decide +kernel)

def cell9736 : QuadraticCell :=
  ⟨48, ![6, 6, 19, 36, 38], ![78, 78, 234, 438, 462], 6544985/10^8, 187755680/10^8⟩
theorem cell9736_ok : cell9736.linearCheck = true ∨ cell9736.check = true :=
  Or.inl (by decide +kernel)

def cell9737 : QuadraticCell :=
  ⟨48, ![6, 6, 19, 36, 39], ![78, 78, 234, 438, 474], 6544985/10^8, 200168617/10^8⟩
theorem cell9737_ok : cell9737.linearCheck = true ∨ cell9737.check = true :=
  Or.inl (by decide +kernel)

def cell9738 : QuadraticCell :=
  ⟨48, ![6, 6, 19, 36, 40], ![78, 78, 234, 438, 486], 6544985/10^8, 212069603/10^8⟩
theorem cell9738_ok : cell9738.linearCheck = true ∨ cell9738.check = true :=
  Or.inl (by decide +kernel)

def cell9739 : QuadraticCell :=
  ⟨48, ![6, 6, 19, 37, 38], ![78, 78, 234, 450, 462], 6544985/10^8, 200806441/10^8⟩
theorem cell9739_ok : cell9739.linearCheck = true ∨ cell9739.check = true :=
  Or.inl (by decide +kernel)

def cell9740 : QuadraticCell :=
  ⟨48, ![6, 6, 19, 37, 39], ![78, 78, 234, 450, 474], 6544985/10^8, 213234734/10^8⟩
theorem cell9740_ok : cell9740.linearCheck = true ∨ cell9740.check = true :=
  Or.inr (by decide +kernel)

def cell9741 : QuadraticCell :=
  ⟨48, ![6, 6, 19, 38, 38], ![78, 78, 234, 462, 462], 6544985/10^8, 213651208/10^8⟩
theorem cell9741_ok : cell9741.linearCheck = true ∨ cell9741.check = true :=
  Or.inr (by decide +kernel)

def cell9742 : QuadraticCell :=
  ⟨48, ![6, 6, 19, 40, 41], ![78, 78, 234, 486, 498], 6544985/10^8, 274373277/10^8⟩
theorem cell9742_ok : cell9742.linearCheck = true ∨ cell9742.check = true :=
  Or.inr (by decide +kernel)

def cell9743 : QuadraticCell :=
  ⟨48, ![6, 6, 19, 41, 41], ![78, 78, 234, 498, 498], 6544985/10^8, 286038631/10^8⟩
theorem cell9743_ok : cell9743.linearCheck = true ∨ cell9743.check = true :=
  Or.inl (by decide +kernel)

def cell9744 : QuadraticCell :=
  ⟨48, ![6, 6, 20, 36, 40], ![78, 78, 246, 438, 486], 6544985/10^8, 204611952/10^8⟩
theorem cell9744_ok : cell9744.linearCheck = true ∨ cell9744.check = true :=
  Or.inl (by decide +kernel)

def cell9745 : QuadraticCell :=
  ⟨48, ![6, 6, 20, 36, 41], ![78, 78, 246, 438, 498], 6544985/10^8, 215552205/10^8⟩
theorem cell9745_ok : cell9745.linearCheck = true ∨ cell9745.check = true :=
  Or.inr (by decide +kernel)

def cell9746 : QuadraticCell :=
  ⟨48, ![6, 6, 20, 37, 40], ![78, 78, 246, 450, 486], 6544985/10^8, 217659051/10^8⟩
theorem cell9746_ok : cell9746.linearCheck = true ∨ cell9746.check = true :=
  Or.inr (by decide +kernel)

def cell9747 : QuadraticCell :=
  ⟨48, ![6, 6, 20, 38, 38], ![78, 78, 246, 462, 462], 6544985/10^8, 206535528/10^8⟩
theorem cell9747_ok : cell9747.linearCheck = true ∨ cell9747.check = true :=
  Or.inl (by decide +kernel)

def cell9748 : QuadraticCell :=
  ⟨48, ![6, 6, 21, 36, 40], ![78, 78, 258, 438, 486], 6544985/10^8, 199273932/10^8⟩
theorem cell9748_ok : cell9748.linearCheck = true ∨ cell9748.check = true :=
  Or.inl (by decide +kernel)

def cell9749 : QuadraticCell :=
  ⟨48, ![6, 6, 21, 36, 41], ![78, 78, 258, 438, 498], 6544985/10^8, 209786662/10^8⟩
theorem cell9749_ok : cell9749.linearCheck = true ∨ cell9749.check = true :=
  Or.inl (by decide +kernel)

def cell9750 : QuadraticCell :=
  ⟨48, ![6, 6, 21, 37, 40], ![78, 78, 258, 450, 486], 6544985/10^8, 212246105/10^8⟩
theorem cell9750_ok : cell9750.linearCheck = true ∨ cell9750.check = true :=
  Or.inr (by decide +kernel)

def cell9751 : QuadraticCell :=
  ⟨48, ![6, 6, 21, 38, 38], ![78, 78, 258, 462, 462], 6544985/10^8, 201581287/10^8⟩
theorem cell9751_ok : cell9751.linearCheck = true ∨ cell9751.check = true :=
  Or.inl (by decide +kernel)

def cell9752 : QuadraticCell :=
  ⟨48, ![6, 6, 21, 38, 39], ![78, 78, 258, 462, 474], 6544985/10^8, 213557141/10^8⟩
theorem cell9752_ok : cell9752.linearCheck = true ∨ cell9752.check = true :=
  Or.inr (by decide +kernel)

def cell9753 : QuadraticCell :=
  ⟨48, ![6, 6, 22, 38, 38], ![78, 78, 270, 462, 462], 6544985/10^8, 199036948/10^8⟩
theorem cell9753_ok : cell9753.linearCheck = true ∨ cell9753.check = true :=
  Or.inl (by decide +kernel)

def cell9754 : QuadraticCell :=
  ⟨48, ![6, 6, 22, 38, 39], ![78, 78, 270, 462, 474], 6544985/10^8, 210663291/10^8⟩
theorem cell9754_ok : cell9754.linearCheck = true ∨ cell9754.check = true :=
  Or.inl (by decide +kernel)

def cell9755 : QuadraticCell :=
  ⟨48, ![6, 6, 23, 38, 38], ![78, 78, 282, 462, 462], 6544985/10^8, 199038789/10^8⟩
theorem cell9755_ok : cell9755.linearCheck = true ∨ cell9755.check = true :=
  Or.inl (by decide +kernel)

def cell9756 : QuadraticCell :=
  ⟨48, ![6, 6, 23, 38, 39], ![78, 78, 282, 462, 474], 6544985/10^8, 210258537/10^8⟩
theorem cell9756_ok : cell9756.linearCheck = true ∨ cell9756.check = true :=
  Or.inl (by decide +kernel)

def cell9757 : QuadraticCell :=
  ⟨48, ![6, 6, 24, 38, 38], ![78, 78, 294, 462, 462], 6544985/10^8, 201586708/10^8⟩
theorem cell9757_ok : cell9757.linearCheck = true ∨ cell9757.check = true :=
  Or.inl (by decide +kernel)

def cell9758 : QuadraticCell :=
  ⟨48, ![6, 6, 24, 38, 39], ![78, 78, 294, 462, 474], 6544985/10^8, 212363974/10^8⟩
theorem cell9758_ok : cell9758.linearCheck = true ∨ cell9758.check = true :=
  Or.inr (by decide +kernel)

def cell9759 : QuadraticCell :=
  ⟨48, ![6, 6, 25, 38, 38], ![78, 78, 306, 462, 462], 6544985/10^8, 206544245/10^8⟩
theorem cell9759_ok : cell9759.linearCheck = true ∨ cell9759.check = true :=
  Or.inl (by decide +kernel)

def cell9760 : QuadraticCell :=
  ⟨48, ![6, 6, 25, 38, 39], ![78, 78, 306, 462, 474], 6544985/10^8, 216871419/10^8⟩
theorem cell9760_ok : cell9760.linearCheck = true ∨ cell9760.check = true :=
  Or.inr (by decide +kernel)

def cell9761 : QuadraticCell :=
  ⟨48, ![6, 6, 26, 38, 38], ![78, 78, 318, 462, 462], 6544985/10^8, 213662803/10^8⟩
theorem cell9761_ok : cell9761.linearCheck = true ∨ cell9761.check = true :=
  Or.inr (by decide +kernel)

def cell9762 : QuadraticCell :=
  ⟨48, ![6, 6, 28, 40, 41], ![78, 78, 342, 486, 498], 6544985/10^8, 277579346/10^8⟩
theorem cell9762_ok : cell9762.linearCheck = true ∨ cell9762.check = true :=
  Or.inr (by decide +kernel)

def cell9763 : QuadraticCell :=
  ⟨48, ![6, 6, 29, 39, 41], ![78, 78, 354, 474, 498], 6544985/10^8, 278708531/10^8⟩
theorem cell9763_ok : cell9763.linearCheck = true ∨ cell9763.check = true :=
  Or.inl (by decide +kernel)

def cell9764 : QuadraticCell :=
  ⟨48, ![6, 6, 29, 40, 40], ![78, 78, 354, 486, 486], 6544985/10^8, 280031383/10^8⟩
theorem cell9764_ok : cell9764.linearCheck = true ∨ cell9764.check = true :=
  Or.inl (by decide +kernel)

def cell9765 : QuadraticCell :=
  ⟨48, ![6, 6, 29, 40, 41], ![78, 78, 354, 486, 498], 6544985/10^8, 287824904/10^8⟩
theorem cell9765_ok : cell9765.linearCheck = true ∨ cell9765.check = true :=
  Or.inl (by decide +kernel)

def cell9766 : QuadraticCell :=
  ⟨48, ![6, 6, 30, 40, 40], ![78, 78, 366, 486, 486], 6544985/10^8, 291645271/10^8⟩
theorem cell9766_ok : cell9766.linearCheck = true ∨ cell9766.check = true :=
  Or.inl (by decide +kernel)

def cell9767 : QuadraticCell :=
  ⟨48, ![6, 6, 30, 40, 41], ![78, 78, 366, 486, 498], 6544985/10^8, 299211013/10^8⟩
theorem cell9767_ok : cell9767.linearCheck = true ∨ cell9767.check = true :=
  Or.inl (by decide +kernel)

def cell9768 : QuadraticCell :=
  ⟨48, ![6, 6, 31, 40, 40], ![78, 78, 378, 486, 486], 6544985/10^8, 304021803/10^8⟩
theorem cell9768_ok : cell9768.linearCheck = true ∨ cell9768.check = true :=
  Or.inl (by decide +kernel)

def cell9769 : QuadraticCell :=
  ⟨48, ![6, 6, 31, 40, 41], ![78, 78, 378, 486, 498], 6544985/10^8, 311429114/10^8⟩
theorem cell9769_ok : cell9769.linearCheck = true ∨ cell9769.check = true :=
  Or.inl (by decide +kernel)

def cell9770 : QuadraticCell :=
  ⟨48, ![6, 7, 7, 22, 22], ![78, 90, 90, 270, 270], 6544985/10^8, 291927104/10^8⟩
theorem cell9770_ok : cell9770.linearCheck = true ∨ cell9770.check = true :=
  Or.inl (by decide +kernel)

def cell9771 : QuadraticCell :=
  ⟨48, ![6, 7, 7, 22, 23], ![78, 90, 90, 270, 282], 6544985/10^8, 278999942/10^8⟩
theorem cell9771_ok : cell9771.linearCheck = true ∨ cell9771.check = true :=
  Or.inl (by decide +kernel)

def cell9772 : QuadraticCell :=
  ⟨48, ![6, 7, 7, 25, 25], ![78, 90, 90, 306, 306], 6544985/10^8, 218021634/10^8⟩
theorem cell9772_ok : cell9772.linearCheck = true ∨ cell9772.check = true :=
  Or.inr (by decide +kernel)

def cell9773 : QuadraticCell :=
  ⟨48, ![6, 7, 8, 22, 22], ![78, 90, 102, 270, 270], 6544985/10^8, 295345383/10^8⟩
theorem cell9773_ok : cell9773.linearCheck = true ∨ cell9773.check = true :=
  Or.inl (by decide +kernel)

def cell9774 : QuadraticCell :=
  ⟨48, ![6, 7, 8, 22, 23], ![78, 90, 102, 270, 282], 6544985/10^8, 282342828/10^8⟩
theorem cell9774_ok : cell9774.linearCheck = true ∨ cell9774.check = true :=
  Or.inl (by decide +kernel)

def cell9775 : QuadraticCell :=
  ⟨48, ![6, 7, 8, 23, 23], ![78, 90, 102, 282, 282], 6544985/10^8, 269347832/10^8⟩
theorem cell9775_ok : cell9775.linearCheck = true ∨ cell9775.check = true :=
  Or.inr (by decide +kernel)

def cell9776 : QuadraticCell :=
  ⟨48, ![6, 7, 9, 22, 22], ![78, 90, 114, 270, 270], 6544985/10^8, 297644618/10^8⟩
theorem cell9776_ok : cell9776.linearCheck = true ∨ cell9776.check = true :=
  Or.inl (by decide +kernel)

def cell9777 : QuadraticCell :=
  ⟨48, ![6, 7, 9, 22, 23], ![78, 90, 114, 270, 282], 6544985/10^8, 284591508/10^8⟩
theorem cell9777_ok : cell9777.linearCheck = true ∨ cell9777.check = true :=
  Or.inl (by decide +kernel)

def cell9778 : QuadraticCell :=
  ⟨48, ![6, 7, 9, 23, 23], ![78, 90, 114, 282, 282], 6544985/10^8, 271541045/10^8⟩
theorem cell9778_ok : cell9778.linearCheck = true ∨ cell9778.check = true :=
  Or.inr (by decide +kernel)

def cell9779 : QuadraticCell :=
  ⟨48, ![6, 7, 10, 22, 22], ![78, 90, 126, 270, 270], 6544985/10^8, 298811604/10^8⟩
theorem cell9779_ok : cell9779.linearCheck = true ∨ cell9779.check = true :=
  Or.inl (by decide +kernel)

def cell9780 : QuadraticCell :=
  ⟨48, ![6, 7, 10, 22, 23], ![78, 90, 126, 270, 282], 6544985/10^8, 285733645/10^8⟩
theorem cell9780_ok : cell9780.linearCheck = true ∨ cell9780.check = true :=
  Or.inl (by decide +kernel)

def cell9781 : QuadraticCell :=
  ⟨48, ![6, 7, 10, 22, 24], ![78, 90, 126, 270, 294], 6544985/10^8, 272810084/10^8⟩
theorem cell9781_ok : cell9781.linearCheck = true ∨ cell9781.check = true :=
  Or.inr (by decide +kernel)

def cell9782 : QuadraticCell :=
  ⟨48, ![6, 7, 10, 23, 23], ![78, 90, 126, 282, 282], 6544985/10^8, 272655941/10^8⟩
theorem cell9782_ok : cell9782.linearCheck = true ∨ cell9782.check = true :=
  Or.inr (by decide +kernel)

def cell9783 : QuadraticCell :=
  ⟨48, ![6, 7, 11, 22, 22], ![78, 90, 138, 270, 270], 6544985/10^8, 298839681/10^8⟩
theorem cell9783_ok : cell9783.linearCheck = true ∨ cell9783.check = true :=
  Or.inl (by decide +kernel)

def cell9784 : QuadraticCell :=
  ⟨48, ![6, 7, 11, 22, 23], ![78, 90, 138, 270, 282], 6544985/10^8, 285763006/10^8⟩
theorem cell9784_ok : cell9784.linearCheck = true ∨ cell9784.check = true :=
  Or.inl (by decide +kernel)

def cell9785 : QuadraticCell :=
  ⟨48, ![6, 7, 11, 22, 24], ![78, 90, 138, 270, 294], 6544985/10^8, 272758969/10^8⟩
theorem cell9785_ok : cell9785.linearCheck = true ∨ cell9785.check = true :=
  Or.inr (by decide +kernel)

def cell9786 : QuadraticCell :=
  ⟨48, ![6, 7, 11, 23, 23], ![78, 90, 138, 282, 282], 6544985/10^8, 272686710/10^8⟩
theorem cell9786_ok : cell9786.linearCheck = true ∨ cell9786.check = true :=
  Or.inr (by decide +kernel)

def cell9787 : QuadraticCell :=
  ⟨48, ![6, 7, 12, 22, 22], ![78, 90, 150, 270, 270], 6544985/10^8, 297728687/10^8⟩
theorem cell9787_ok : cell9787.linearCheck = true ∨ cell9787.check = true :=
  Or.inl (by decide +kernel)

def cell9788 : QuadraticCell :=
  ⟨48, ![6, 7, 12, 22, 23], ![78, 90, 150, 270, 282], 6544985/10^8, 284679432/10^8⟩
theorem cell9788_ok : cell9788.linearCheck = true ∨ cell9788.check = true :=
  Or.inl (by decide +kernel)

def cell9789 : QuadraticCell :=
  ⟨48, ![6, 7, 12, 22, 24], ![78, 90, 150, 270, 294], 6544985/10^8, 271623523/10^8⟩
theorem cell9789_ok : cell9789.linearCheck = true ∨ cell9789.check = true :=
  Or.inr (by decide +kernel)

def cell9790 : QuadraticCell :=
  ⟨48, ![6, 7, 12, 23, 23], ![78, 90, 150, 282, 282], 6544985/10^8, 271633194/10^8⟩
theorem cell9790_ok : cell9790.linearCheck = true ∨ cell9790.check = true :=
  Or.inr (by decide +kernel)

def cell9791 : QuadraticCell :=
  ⟨48, ![6, 7, 13, 22, 22], ![78, 90, 162, 270, 270], 6544985/10^8, 295484965/10^8⟩
theorem cell9791_ok : cell9791.linearCheck = true ∨ cell9791.check = true :=
  Or.inl (by decide +kernel)

def cell9792 : QuadraticCell :=
  ⟨48, ![6, 7, 13, 22, 23], ![78, 90, 162, 270, 282], 6544985/10^8, 282488835/10^8⟩
theorem cell9792_ok : cell9792.linearCheck = true ∨ cell9792.check = true :=
  Or.inl (by decide +kernel)

def cell9793 : QuadraticCell :=
  ⟨48, ![6, 7, 14, 34, 36], ![78, 90, 174, 414, 438], 6544985/10^8, 184802880/10^8⟩
theorem cell9793_ok : cell9793.linearCheck = true ∨ cell9793.check = true :=
  Or.inl (by decide +kernel)

def cell9794 : QuadraticCell :=
  ⟨48, ![6, 7, 14, 34, 37], ![78, 90, 174, 414, 450], 6544985/10^8, 197702757/10^8⟩
theorem cell9794_ok : cell9794.linearCheck = true ∨ cell9794.check = true :=
  Or.inl (by decide +kernel)

def cell9795 : QuadraticCell :=
  ⟨48, ![6, 7, 14, 34, 38], ![78, 90, 174, 414, 462], 6544985/10^8, 210777877/10^8⟩
theorem cell9795_ok : cell9795.linearCheck = true ∨ cell9795.check = true :=
  Or.inl (by decide +kernel)

def cell9796 : QuadraticCell :=
  ⟨48, ![6, 7, 14, 35, 36], ![78, 90, 174, 426, 438], 6544985/10^8, 196747733/10^8⟩
theorem cell9796_ok : cell9796.linearCheck = true ∨ cell9796.check = true :=
  Or.inl (by decide +kernel)

def cell9797 : QuadraticCell :=
  ⟨48, ![6, 7, 14, 35, 37], ![78, 90, 174, 426, 450], 6544985/10^8, 209700956/10^8⟩
theorem cell9797_ok : cell9797.linearCheck = true ∨ cell9797.check = true :=
  Or.inl (by decide +kernel)

def cell9798 : QuadraticCell :=
  ⟨48, ![6, 7, 14, 36, 36], ![78, 90, 174, 438, 438], 6544985/10^8, 209366533/10^8⟩
theorem cell9798_ok : cell9798.linearCheck = true ∨ cell9798.check = true :=
  Or.inl (by decide +kernel)

def cell9799 : QuadraticCell :=
  ⟨48, ![6, 7, 14, 39, 39], ![78, 90, 174, 474, 474], 6544985/10^8, 287402285/10^8⟩
theorem cell9799_ok : cell9799.linearCheck = true ∨ cell9799.check = true :=
  Or.inl (by decide +kernel)

def cell9800 : QuadraticCell :=
  ⟨48, ![6, 7, 15, 34, 36], ![78, 90, 186, 414, 438], 6544985/10^8, 171778717/10^8⟩
theorem cell9800_ok : cell9800.linearCheck = true ∨ cell9800.check = true :=
  Or.inl (by decide +kernel)

def cell9801 : QuadraticCell :=
  ⟨48, ![6, 7, 15, 34, 37], ![78, 90, 186, 414, 450], 6544985/10^8, 184693415/10^8⟩
theorem cell9801_ok : cell9801.linearCheck = true ∨ cell9801.check = true :=
  Or.inl (by decide +kernel)

def cell9802 : QuadraticCell :=
  ⟨48, ![6, 7, 15, 34, 38], ![78, 90, 186, 414, 462], 6544985/10^8, 197770860/10^8⟩
theorem cell9802_ok : cell9802.linearCheck = true ∨ cell9802.check = true :=
  Or.inl (by decide +kernel)

def cell9803 : QuadraticCell :=
  ⟨48, ![6, 7, 15, 34, 39], ![78, 90, 186, 414, 474], 6544985/10^8, 210777877/10^8⟩
theorem cell9803_ok : cell9803.linearCheck = true ∨ cell9803.check = true :=
  Or.inl (by decide +kernel)

def cell9804 : QuadraticCell :=
  ⟨48, ![6, 7, 15, 35, 36], ![78, 90, 186, 426, 438], 6544985/10^8, 183763801/10^8⟩
theorem cell9804_ok : cell9804.linearCheck = true ∨ cell9804.check = true :=
  Or.inl (by decide +kernel)

def cell9805 : QuadraticCell :=
  ⟨48, ![6, 7, 15, 35, 37], ![78, 90, 186, 426, 450], 6544985/10^8, 196731822/10^8⟩
theorem cell9805_ok : cell9805.linearCheck = true ∨ cell9805.check = true :=
  Or.inl (by decide +kernel)

def cell9806 : QuadraticCell :=
  ⟨48, ![6, 7, 15, 35, 38], ![78, 90, 186, 426, 462], 6544985/10^8, 209812350/10^8⟩
theorem cell9806_ok : cell9806.linearCheck = true ∨ cell9806.check = true :=
  Or.inl (by decide +kernel)

def cell9807 : QuadraticCell :=
  ⟨48, ![6, 7, 15, 36, 36], ![78, 90, 186, 438, 438], 6544985/10^8, 196411946/10^8⟩
theorem cell9807_ok : cell9807.linearCheck = true ∨ cell9807.check = true :=
  Or.inl (by decide +kernel)

def cell9808 : QuadraticCell :=
  ⟨48, ![6, 7, 15, 36, 37], ![78, 90, 186, 438, 450], 6544985/10^8, 209406795/10^8⟩
theorem cell9808_ok : cell9808.linearCheck = true ∨ cell9808.check = true :=
  Or.inl (by decide +kernel)

def cell9809 : QuadraticCell :=
  ⟨48, ![6, 7, 16, 34, 38], ![78, 90, 198, 414, 462], 6544985/10^8, 185092882/10^8⟩
theorem cell9809_ok : cell9809.linearCheck = true ∨ cell9809.check = true :=
  Or.inl (by decide +kernel)

def cell9810 : QuadraticCell :=
  ⟨48, ![6, 7, 16, 34, 39], ![78, 90, 198, 414, 474], 6544985/10^8, 198075989/10^8⟩
theorem cell9810_ok : cell9810.linearCheck = true ∨ cell9810.check = true :=
  Or.inl (by decide +kernel)

def cell9811 : QuadraticCell :=
  ⟨48, ![6, 7, 16, 35, 38], ![78, 90, 198, 426, 462], 6544985/10^8, 197220167/10^8⟩
theorem cell9811_ok : cell9811.linearCheck = true ∨ cell9811.check = true :=
  Or.inl (by decide +kernel)

def cell9812 : QuadraticCell :=
  ⟨48, ![6, 7, 16, 35, 39], ![78, 90, 198, 426, 474], 6544985/10^8, 210159166/10^8⟩
theorem cell9812_ok : cell9812.linearCheck = true ∨ cell9812.check = true :=
  Or.inl (by decide +kernel)

def cell9813 : QuadraticCell :=
  ⟨48, ![6, 7, 16, 36, 36], ![78, 90, 198, 438, 438], 6544985/10^8, 183854746/10^8⟩
theorem cell9813_ok : cell9813.linearCheck = true ∨ cell9813.check = true :=
  Or.inl (by decide +kernel)

def cell9814 : QuadraticCell :=
  ⟨48, ![6, 7, 16, 36, 37], ![78, 90, 198, 438, 450], 6544985/10^8, 196875505/10^8⟩
theorem cell9814_ok : cell9814.linearCheck = true ∨ cell9814.check = true :=
  Or.inl (by decide +kernel)

def cell9815 : QuadraticCell :=
  ⟨48, ![6, 7, 16, 36, 38], ![78, 90, 198, 438, 462], 6544985/10^8, 209947080/10^8⟩
theorem cell9815_ok : cell9815.linearCheck = true ∨ cell9815.check = true :=
  Or.inl (by decide +kernel)

def cell9816 : QuadraticCell :=
  ⟨48, ![6, 7, 16, 37, 37], ![78, 90, 198, 450, 450], 6544985/10^8, 209903708/10^8⟩
theorem cell9816_ok : cell9816.linearCheck = true ∨ cell9816.check = true :=
  Or.inl (by decide +kernel)

def cell9817 : QuadraticCell :=
  ⟨48, ![6, 7, 16, 39, 41], ![78, 90, 198, 474, 498], 6544985/10^8, 286528712/10^8⟩
theorem cell9817_ok : cell9817.linearCheck = true ∨ cell9817.check = true :=
  Or.inl (by decide +kernel)

def cell9818 : QuadraticCell :=
  ⟨48, ![6, 7, 16, 40, 40], ![78, 90, 198, 486, 486], 6544985/10^8, 287068935/10^8⟩
theorem cell9818_ok : cell9818.linearCheck = true ∨ cell9818.check = true :=
  Or.inl (by decide +kernel)

def cell9819 : QuadraticCell :=
  ⟨48, ![6, 7, 16, 40, 41], ![78, 90, 198, 486, 498], 6544985/10^8, 299211013/10^8⟩
theorem cell9819_ok : cell9819.linearCheck = true ∨ cell9819.check = true :=
  Or.inl (by decide +kernel)

def cell9820 : QuadraticCell :=
  ⟨48, ![6, 7, 17, 34, 38], ![78, 90, 210, 414, 462], 6544985/10^8, 173056498/10^8⟩
theorem cell9820_ok : cell9820.linearCheck = true ∨ cell9820.check = true :=
  Or.inl (by decide +kernel)

def cell9821 : QuadraticCell :=
  ⟨48, ![6, 7, 17, 34, 39], ![78, 90, 210, 414, 474], 6544985/10^8, 185991205/10^8⟩
theorem cell9821_ok : cell9821.linearCheck = true ∨ cell9821.check = true :=
  Or.inl (by decide +kernel)

def cell9822 : QuadraticCell :=
  ⟨48, ![6, 7, 17, 35, 38], ![78, 90, 210, 426, 462], 6544985/10^8, 185318630/10^8⟩
theorem cell9822_ok : cell9822.linearCheck = true ∨ cell9822.check = true :=
  Or.inl (by decide +kernel)

def cell9823 : QuadraticCell :=
  ⟨48, ![6, 7, 17, 35, 39], ![78, 90, 210, 426, 474], 6544985/10^8, 198200732/10^8⟩
theorem cell9823_ok : cell9823.linearCheck = true ∨ cell9823.check = true :=
  Or.inl (by decide +kernel)

def cell9824 : QuadraticCell :=
  ⟨48, ![6, 7, 17, 36, 36], ![78, 90, 210, 438, 438], 6544985/10^8, 172019747/10^8⟩
theorem cell9824_ok : cell9824.linearCheck = true ∨ cell9824.check = true :=
  Or.inl (by decide +kernel)

def cell9825 : QuadraticCell :=
  ⟨48, ![6, 7, 17, 36, 37], ![78, 90, 210, 438, 450], 6544985/10^8, 185072503/10^8⟩
theorem cell9825_ok : cell9825.linearCheck = true ∨ cell9825.check = true :=
  Or.inl (by decide +kernel)

def cell9826 : QuadraticCell :=
  ⟨48, ![6, 7, 17, 36, 38], ![78, 90, 210, 438, 462], 6544985/10^8, 198124928/10^8⟩
theorem cell9826_ok : cell9826.linearCheck = true ∨ cell9826.check = true :=
  Or.inl (by decide +kernel)

def cell9827 : QuadraticCell :=
  ⟨48, ![6, 7, 17, 36, 39], ![78, 90, 210, 438, 474], 6544985/10^8, 210974357/10^8⟩
theorem cell9827_ok : cell9827.linearCheck = true ∨ cell9827.check = true :=
  Or.inl (by decide +kernel)

def cell9828 : QuadraticCell :=
  ⟨48, ![6, 7, 17, 37, 37], ![78, 90, 210, 450, 450], 6544985/10^8, 198128935/10^8⟩
theorem cell9828_ok : cell9828.linearCheck = true ∨ cell9828.check = true :=
  Or.inl (by decide +kernel)

def cell9829 : QuadraticCell :=
  ⟨48, ![6, 7, 17, 37, 38], ![78, 90, 210, 450, 462], 6544985/10^8, 211177670/10^8⟩
theorem cell9829_ok : cell9829.linearCheck = true ∨ cell9829.check = true :=
  Or.inl (by decide +kernel)

def cell9830 : QuadraticCell :=
  ⟨48, ![6, 7, 17, 40, 41], ![78, 90, 210, 486, 498], 6544985/10^8, 287068935/10^8⟩
theorem cell9830_ok : cell9830.linearCheck = true ∨ cell9830.check = true :=
  Or.inl (by decide +kernel)

def cell9831 : QuadraticCell :=
  ⟨48, ![6, 7, 18, 36, 38], ![78, 90, 222, 438, 462], 6544985/10^8, 187374598/10^8⟩
theorem cell9831_ok : cell9831.linearCheck = true ∨ cell9831.check = true :=
  Or.inl (by decide +kernel)

def cell9832 : QuadraticCell :=
  ⟨48, ![6, 7, 18, 36, 39], ![78, 90, 222, 438, 474], 6544985/10^8, 200124401/10^8⟩
theorem cell9832_ok : cell9832.linearCheck = true ∨ cell9832.check = true :=
  Or.inl (by decide +kernel)

def cell9833 : QuadraticCell :=
  ⟨48, ![6, 7, 18, 36, 40], ![78, 90, 222, 438, 486], 6544985/10^8, 212464155/10^8⟩
theorem cell9833_ok : cell9833.linearCheck = true ∨ cell9833.check = true :=
  Or.inr (by decide +kernel)

def cell9834 : QuadraticCell :=
  ⟨48, ![6, 7, 18, 37, 38], ![78, 90, 222, 450, 462], 6544985/10^8, 200450172/10^8⟩
theorem cell9834_ok : cell9834.linearCheck = true ∨ cell9834.check = true :=
  Or.inl (by decide +kernel)

def cell9835 : QuadraticCell :=
  ⟨48, ![6, 7, 18, 37, 39], ![78, 90, 222, 450, 474], 6544985/10^8, 213193228/10^8⟩
theorem cell9835_ok : cell9835.linearCheck = true ∨ cell9835.check = true :=
  Or.inr (by decide +kernel)

def cell9836 : QuadraticCell :=
  ⟨48, ![6, 7, 18, 38, 38], ![78, 90, 222, 462, 462], 6544985/10^8, 213464404/10^8⟩
theorem cell9836_ok : cell9836.linearCheck = true ∨ cell9836.check = true :=
  Or.inr (by decide +kernel)

def cell9837 : QuadraticCell :=
  ⟨48, ![6, 7, 18, 40, 41], ![78, 90, 222, 486, 498], 6544985/10^8, 275796658/10^8⟩
theorem cell9837_ok : cell9837.linearCheck = true ∨ cell9837.check = true :=
  Or.inr (by decide +kernel)

def cell9838 : QuadraticCell :=
  ⟨48, ![6, 7, 19, 36, 38], ![78, 90, 234, 438, 462], 6544985/10^8, 178089710/10^8⟩
theorem cell9838_ok : cell9838.linearCheck = true ∨ cell9838.check = true :=
  Or.inl (by decide +kernel)

def cell9839 : QuadraticCell :=
  ⟨48, ![6, 7, 19, 36, 39], ![78, 90, 234, 438, 474], 6544985/10^8, 190683302/10^8⟩
theorem cell9839_ok : cell9839.linearCheck = true ∨ cell9839.check = true :=
  Or.inl (by decide +kernel)

def cell9840 : QuadraticCell :=
  ⟨48, ![6, 7, 19, 36, 40], ![78, 90, 234, 438, 486], 6544985/10^8, 202818161/10^8⟩
theorem cell9840_ok : cell9840.linearCheck = true ∨ cell9840.check = true :=
  Or.inl (by decide +kernel)

def cell9841 : QuadraticCell :=
  ⟨48, ![6, 7, 19, 36, 41], ![78, 90, 234, 438, 498], 6544985/10^8, 214381660/10^8⟩
theorem cell9841_ok : cell9841.linearCheck = true ∨ cell9841.check = true :=
  Or.inr (by decide +kernel)

def cell9842 : QuadraticCell :=
  ⟨48, ![6, 7, 19, 37, 38], ![78, 90, 234, 450, 462], 6544985/10^8, 191167467/10^8⟩
theorem cell9842_ok : cell9842.linearCheck = true ∨ cell9842.check = true :=
  Or.inl (by decide +kernel)

def cell9843 : QuadraticCell :=
  ⟨48, ![6, 7, 19, 37, 39], ![78, 90, 234, 450, 474], 6544985/10^8, 203763889/10^8⟩
theorem cell9843_ok : cell9843.linearCheck = true ∨ cell9843.check = true :=
  Or.inl (by decide +kernel)

def cell9844 : QuadraticCell :=
  ⟨48, ![6, 7, 19, 37, 40], ![78, 90, 234, 450, 486], 6544985/10^8, 215895725/10^8⟩
theorem cell9844_ok : cell9844.linearCheck = true ∨ cell9844.check = true :=
  Or.inr (by decide +kernel)

def cell9845 : QuadraticCell :=
  ⟨48, ![6, 7, 19, 38, 38], ![78, 90, 234, 462, 462], 6544985/10^8, 204108527/10^8⟩
theorem cell9845_ok : cell9845.linearCheck = true ∨ cell9845.check = true :=
  Or.inl (by decide +kernel)

def cell9846 : QuadraticCell :=
  ⟨48, ![6, 7, 19, 38, 39], ![78, 90, 234, 462, 474], 6544985/10^8, 216735532/10^8⟩
theorem cell9846_ok : cell9846.linearCheck = true ∨ cell9846.check = true :=
  Or.inr (by decide +kernel)

def cell9847 : QuadraticCell :=
  ⟨48, ![6, 7, 20, 36, 40], ![78, 90, 246, 438, 486], 6544985/10^8, 194892468/10^8⟩
theorem cell9847_ok : cell9847.linearCheck = true ∨ cell9847.check = true :=
  Or.inl (by decide +kernel)

def cell9848 : QuadraticCell :=
  ⟨48, ![6, 7, 20, 36, 41], ![78, 90, 246, 438, 498], 6544985/10^8, 206133954/10^8⟩
theorem cell9848_ok : cell9848.linearCheck = true ∨ cell9848.check = true :=
  Or.inl (by decide +kernel)

def cell9849 : QuadraticCell :=
  ⟨48, ![6, 7, 20, 37, 40], ![78, 90, 246, 450, 486], 6544985/10^8, 207967570/10^8⟩
theorem cell9849_ok : cell9849.linearCheck = true ∨ cell9849.check = true :=
  Or.inl (by decide +kernel)

def cell9850 : QuadraticCell :=
  ⟨48, ![6, 7, 20, 38, 38], ![78, 90, 246, 462, 462], 6544985/10^8, 196534245/10^8⟩
theorem cell9850_ok : cell9850.linearCheck = true ∨ cell9850.check = true :=
  Or.inl (by decide +kernel)

def cell9851 : QuadraticCell :=
  ⟨48, ![6, 7, 20, 38, 39], ![78, 90, 246, 462, 474], 6544985/10^8, 208969423/10^8⟩
theorem cell9851_ok : cell9851.linearCheck = true ∨ cell9851.check = true :=
  Or.inl (by decide +kernel)

def cell9852 : QuadraticCell :=
  ⟨48, ![6, 7, 21, 36, 40], ![78, 90, 258, 438, 486], 6544985/10^8, 189046434/10^8⟩
theorem cell9852_ok : cell9852.linearCheck = true ∨ cell9852.check = true :=
  Or.inl (by decide +kernel)

def cell9853 : QuadraticCell :=
  ⟨48, ![6, 7, 21, 36, 41], ![78, 90, 258, 438, 498], 6544985/10^8, 199875782/10^8⟩
theorem cell9853_ok : cell9853.linearCheck = true ∨ cell9853.check = true :=
  Or.inl (by decide +kernel)

def cell9854 : QuadraticCell :=
  ⟨48, ![6, 7, 21, 37, 40], ![78, 90, 258, 450, 486], 6544985/10^8, 202076439/10^8⟩
theorem cell9854_ok : cell9854.linearCheck = true ∨ cell9854.check = true :=
  Or.inl (by decide +kernel)

def cell9855 : QuadraticCell :=
  ⟨48, ![6, 7, 21, 37, 41], ![78, 90, 258, 450, 498], 6544985/10^8, 212939006/10^8⟩
theorem cell9855_ok : cell9855.linearCheck = true ∨ cell9855.check = true :=
  Or.inr (by decide +kernel)

def cell9856 : QuadraticCell :=
  ⟨48, ![6, 7, 21, 38, 38], ![78, 90, 258, 462, 462], 6544985/10^8, 191089589/10^8⟩
theorem cell9856_ok : cell9856.linearCheck = true ∨ cell9856.check = true :=
  Or.inl (by decide +kernel)

def cell9857 : QuadraticCell :=
  ⟨48, ![6, 7, 21, 38, 39], ![78, 90, 258, 462, 474], 6544985/10^8, 203262799/10^8⟩
theorem cell9857_ok : cell9857.linearCheck = true ∨ cell9857.check = true :=
  Or.inl (by decide +kernel)

def cell9858 : QuadraticCell :=
  ⟨48, ![6, 7, 21, 39, 39], ![78, 90, 258, 474, 474], 6544985/10^8, 215542352/10^8⟩
theorem cell9858_ok : cell9858.linearCheck = true ∨ cell9858.check = true :=
  Or.inr (by decide +kernel)

def cell9859 : QuadraticCell :=
  ⟨48, ![6, 7, 22, 38, 38], ![78, 90, 270, 462, 462], 6544985/10^8, 188055752/10^8⟩
theorem cell9859_ok : cell9859.linearCheck = true ∨ cell9859.check = true :=
  Or.inl (by decide +kernel)

def cell9860 : QuadraticCell :=
  ⟨48, ![6, 7, 22, 38, 39], ![78, 90, 270, 462, 474], 6544985/10^8, 199892919/10^8⟩
theorem cell9860_ok : cell9860.linearCheck = true ∨ cell9860.check = true :=
  Or.inl (by decide +kernel)

def cell9861 : QuadraticCell :=
  ⟨48, ![6, 7, 22, 39, 39], ![78, 90, 270, 474, 474], 6544985/10^8, 211876373/10^8⟩
theorem cell9861_ok : cell9861.linearCheck = true ∨ cell9861.check = true :=
  Or.inl (by decide +kernel)

def cell9862 : QuadraticCell :=
  ⟨48, ![6, 7, 23, 38, 38], ![78, 90, 282, 462, 462], 6544985/10^8, 187602228/10^8⟩
theorem cell9862_ok : cell9862.linearCheck = true ∨ cell9862.check = true :=
  Or.inl (by decide +kernel)

def cell9863 : QuadraticCell :=
  ⟨48, ![6, 7, 23, 38, 39], ![78, 90, 282, 462, 474], 6544985/10^8, 199036947/10^8⟩
theorem cell9863_ok : cell9863.linearCheck = true ∨ cell9863.check = true :=
  Or.inl (by decide +kernel)

def cell9864 : QuadraticCell :=
  ⟨48, ![6, 7, 23, 39, 39], ![78, 90, 282, 474, 474], 6544985/10^8, 210663290/10^8⟩
theorem cell9864_ok : cell9864.linearCheck = true ∨ cell9864.check = true :=
  Or.inl (by decide +kernel)

def cell9865 : QuadraticCell :=
  ⟨48, ![6, 7, 24, 38, 38], ![78, 90, 294, 462, 462], 6544985/10^8, 189755200/10^8⟩
theorem cell9865_ok : cell9865.linearCheck = true ∨ cell9865.check = true :=
  Or.inl (by decide +kernel)

def cell9866 : QuadraticCell :=
  ⟨48, ![6, 7, 24, 38, 39], ![78, 90, 294, 462, 474], 6544985/10^8, 200741599/10^8⟩
theorem cell9866_ok : cell9866.linearCheck = true ∨ cell9866.check = true :=
  Or.inl (by decide +kernel)

def cell9867 : QuadraticCell :=
  ⟨48, ![6, 7, 24, 39, 39], ![78, 90, 294, 474, 474], 6544985/10^8, 211965915/10^8⟩
theorem cell9867_ok : cell9867.linearCheck = true ∨ cell9867.check = true :=
  Or.inl (by decide +kernel)

def cell9868 : QuadraticCell :=
  ⟨48, ![6, 7, 25, 38, 38], ![78, 90, 306, 462, 462], 6544985/10^8, 194392347/10^8⟩
theorem cell9868_ok : cell9868.linearCheck = true ∨ cell9868.check = true :=
  Or.inl (by decide +kernel)

def cell9869 : QuadraticCell :=
  ⟨48, ![6, 7, 25, 38, 39], ![78, 90, 306, 462, 474], 6544985/10^8, 204914541/10^8⟩
theorem cell9869_ok : cell9869.linearCheck = true ∨ cell9869.check = true :=
  Or.inl (by decide +kernel)

def cell9870 : QuadraticCell :=
  ⟨48, ![6, 7, 25, 39, 39], ![78, 90, 306, 474, 474], 6544985/10^8, 215716849/10^8⟩
theorem cell9870_ok : cell9870.linearCheck = true ∨ cell9870.check = true :=
  Or.inr (by decide +kernel)

def cell9871 : QuadraticCell :=
  ⟨48, ![6, 7, 26, 38, 38], ![78, 90, 318, 462, 462], 6544985/10^8, 201266398/10^8⟩
theorem cell9871_ok : cell9871.linearCheck = true ∨ cell9871.check = true :=
  Or.inl (by decide +kernel)

def cell9872 : QuadraticCell :=
  ⟨48, ![6, 7, 26, 38, 39], ![78, 90, 318, 462, 474], 6544985/10^8, 211341147/10^8⟩
theorem cell9872_ok : cell9872.linearCheck = true ∨ cell9872.check = true :=
  Or.inl (by decide +kernel)

def cell9873 : QuadraticCell :=
  ⟨48, ![6, 7, 27, 38, 38], ![78, 90, 330, 462, 462], 6544985/10^8, 210047220/10^8⟩
theorem cell9873_ok : cell9873.linearCheck = true ∨ cell9873.check = true :=
  Or.inl (by decide +kernel)

def cell9874 : QuadraticCell :=
  ⟨48, ![6, 7, 30, 40, 40], ![78, 90, 366, 486, 486], 6544985/10^8, 279332913/10^8⟩
theorem cell9874_ok : cell9874.linearCheck = true ∨ cell9874.check = true :=
  Or.inl (by decide +kernel)

def cell9875 : QuadraticCell :=
  ⟨48, ![6, 7, 31, 40, 40], ![78, 90, 378, 486, 486], 6544985/10^8, 291645271/10^8⟩
theorem cell9875_ok : cell9875.linearCheck = true ∨ cell9875.check = true :=
  Or.inl (by decide +kernel)

def cell9876 : QuadraticCell :=
  ⟨48, ![6, 8, 8, 22, 22], ![78, 102, 102, 270, 270], 6544985/10^8, 299296780/10^8⟩
theorem cell9876_ok : cell9876.linearCheck = true ∨ cell9876.check = true :=
  Or.inl (by decide +kernel)

def cell9877 : QuadraticCell :=
  ⟨48, ![6, 8, 8, 22, 23], ![78, 102, 102, 270, 282], 6544985/10^8, 286244970/10^8⟩
theorem cell9877_ok : cell9877.linearCheck = true ∨ cell9877.check = true :=
  Or.inl (by decide +kernel)

def cell9878 : QuadraticCell :=
  ⟨48, ![6, 8, 8, 22, 24], ![78, 102, 102, 270, 294], 6544985/10^8, 273434146/10^8⟩
theorem cell9878_ok : cell9878.linearCheck = true ∨ cell9878.check = true :=
  Or.inr (by decide +kernel)

def cell9879 : QuadraticCell :=
  ⟨48, ![6, 8, 8, 23, 23], ![78, 102, 102, 282, 282], 6544985/10^8, 273195916/10^8⟩
theorem cell9879_ok : cell9879.linearCheck = true ∨ cell9879.check = true :=
  Or.inr (by decide +kernel)

def cell9880 : QuadraticCell :=
  ⟨48, ![6, 8, 8, 25, 25], ![78, 102, 102, 306, 306], 6544985/10^8, 223268982/10^8⟩
theorem cell9880_ok : cell9880.linearCheck = true ∨ cell9880.check = true :=
  Or.inr (by decide +kernel)

def cell9881 : QuadraticCell :=
  ⟨48, ![6, 8, 9, 22, 22], ![78, 102, 114, 270, 270], 6544985/10^8, 302127892/10^8⟩
theorem cell9881_ok : cell9881.linearCheck = true ∨ cell9881.check = true :=
  Or.inl (by decide +kernel)

def cell9882 : QuadraticCell :=
  ⟨48, ![6, 8, 9, 22, 23], ![78, 102, 114, 270, 282], 6544985/10^8, 289050713/10^8⟩
theorem cell9882_ok : cell9882.linearCheck = true ∨ cell9882.check = true :=
  Or.inl (by decide +kernel)

def cell9883 : QuadraticCell :=
  ⟨48, ![6, 8, 9, 22, 24], ![78, 102, 114, 270, 294], 6544985/10^8, 276132953/10^8⟩
theorem cell9883_ok : cell9883.linearCheck = true ∨ cell9883.check = true :=
  Or.inr (by decide +kernel)

def cell9884 : QuadraticCell :=
  ⟨48, ![6, 8, 9, 23, 23], ![78, 102, 114, 282, 282], 6544985/10^8, 275973860/10^8⟩
theorem cell9884_ok : cell9884.linearCheck = true ∨ cell9884.check = true :=
  Or.inr (by decide +kernel)

def cell9885 : QuadraticCell :=
  ⟨48, ![6, 8, 10, 22, 22], ![78, 102, 126, 270, 270], 6544985/10^8, 303822094/10^8⟩
theorem cell9885_ok : cell9885.linearCheck = true ∨ cell9885.check = true :=
  Or.inl (by decide +kernel)

def cell9886 : QuadraticCell :=
  ⟨48, ![6, 8, 10, 22, 23], ![78, 102, 126, 270, 282], 6544985/10^8, 290744302/10^8⟩
theorem cell9886_ok : cell9886.linearCheck = true ∨ cell9886.check = true :=
  Or.inl (by decide +kernel)

def cell9887 : QuadraticCell :=
  ⟨48, ![6, 8, 10, 22, 24], ![78, 102, 126, 270, 294], 6544985/10^8, 277745878/10^8⟩
theorem cell9887_ok : cell9887.linearCheck = true ∨ cell9887.check = true :=
  Or.inl (by decide +kernel)

def cell9888 : QuadraticCell :=
  ⟨48, ![6, 8, 10, 23, 23], ![78, 102, 126, 282, 282], 6544985/10^8, 277666777/10^8⟩
theorem cell9888_ok : cell9888.linearCheck = true ∨ cell9888.check = true :=
  Or.inr (by decide +kernel)

def cell9889 : QuadraticCell :=
  ⟨48, ![6, 8, 10, 24, 27], ![78, 102, 126, 294, 330], 6544985/10^8, 215955071/10^8⟩
theorem cell9889_ok : cell9889.linearCheck = true ∨ cell9889.check = true :=
  Or.inr (by decide +kernel)

def cell9890 : QuadraticCell :=
  ⟨48, ![6, 8, 10, 25, 26], ![78, 102, 126, 306, 318], 6544985/10^8, 214494800/10^8⟩
theorem cell9890_ok : cell9890.linearCheck = true ∨ cell9890.check = true :=
  Or.inr (by decide +kernel)

def cell9891 : QuadraticCell :=
  ⟨48, ![6, 8, 10, 25, 27], ![78, 102, 126, 306, 330], 6544985/10^8, 203571963/10^8⟩
theorem cell9891_ok : cell9891.linearCheck = true ∨ cell9891.check = true :=
  Or.inl (by decide +kernel)

def cell9892 : QuadraticCell :=
  ⟨48, ![6, 8, 11, 22, 22], ![78, 102, 138, 270, 270], 6544985/10^8, 304369514/10^8⟩
theorem cell9892_ok : cell9892.linearCheck = true ∨ cell9892.check = true :=
  Or.inl (by decide +kernel)

def cell9893 : QuadraticCell :=
  ⟨48, ![6, 8, 11, 22, 23], ![78, 102, 138, 270, 282], 6544985/10^8, 291316298/10^8⟩
theorem cell9893_ok : cell9893.linearCheck = true ∨ cell9893.check = true :=
  Or.inl (by decide +kernel)

def cell9894 : QuadraticCell :=
  ⟨48, ![6, 8, 11, 22, 24], ![78, 102, 138, 270, 294], 6544985/10^8, 278264339/10^8⟩
theorem cell9894_ok : cell9894.linearCheck = true ∨ cell9894.check = true :=
  Or.inl (by decide +kernel)

def cell9895 : QuadraticCell :=
  ⟨48, ![6, 8, 11, 23, 23], ![78, 102, 138, 282, 282], 6544985/10^8, 278265656/10^8⟩
theorem cell9895_ok : cell9895.linearCheck = true ∨ cell9895.check = true :=
  Or.inl (by decide +kernel)

def cell9896 : QuadraticCell :=
  ⟨48, ![6, 8, 11, 24, 27], ![78, 102, 138, 294, 330], 6544985/10^8, 215614395/10^8⟩
theorem cell9896_ok : cell9896.linearCheck = true ∨ cell9896.check = true :=
  Or.inr (by decide +kernel)

def cell9897 : QuadraticCell :=
  ⟨48, ![6, 8, 11, 25, 26], ![78, 102, 138, 306, 318], 6544985/10^8, 214344412/10^8⟩
theorem cell9897_ok : cell9897.linearCheck = true ∨ cell9897.check = true :=
  Or.inr (by decide +kernel)

def cell9898 : QuadraticCell :=
  ⟨48, ![6, 8, 11, 25, 27], ![78, 102, 138, 306, 330], 6544985/10^8, 202992486/10^8⟩
theorem cell9898_ok : cell9898.linearCheck = true ∨ cell9898.check = true :=
  Or.inl (by decide +kernel)

def cell9899 : QuadraticCell :=
  ⟨48, ![6, 8, 12, 22, 22], ![78, 102, 150, 270, 270], 6544985/10^8, 303766977/10^8⟩
theorem cell9899_ok : cell9899.linearCheck = true ∨ cell9899.check = true :=
  Or.inl (by decide +kernel)

def cell9900 : QuadraticCell :=
  ⟨48, ![6, 8, 12, 22, 23], ![78, 102, 150, 270, 282], 6544985/10^8, 290763525/10^8⟩
theorem cell9900_ok : cell9900.linearCheck = true ∨ cell9900.check = true :=
  Or.inl (by decide +kernel)

def cell9901 : QuadraticCell :=
  ⟨48, ![6, 8, 12, 22, 24], ![78, 102, 150, 270, 294], 6544985/10^8, 277685586/10^8⟩
theorem cell9901_ok : cell9901.linearCheck = true ∨ cell9901.check = true :=
  Or.inl (by decide +kernel)

def cell9902 : QuadraticCell :=
  ⟨48, ![6, 8, 12, 23, 23], ![78, 102, 150, 282, 282], 6544985/10^8, 277767320/10^8⟩
theorem cell9902_ok : cell9902.linearCheck = true ∨ cell9902.check = true :=
  Or.inl (by decide +kernel)

def cell9903 : QuadraticCell :=
  ⟨48, ![6, 8, 12, 24, 27], ![78, 102, 150, 294, 330], 6544985/10^8, 214355507/10^8⟩
theorem cell9903_ok : cell9903.linearCheck = true ∨ cell9903.check = true :=
  Or.inr (by decide +kernel)

def cell9904 : QuadraticCell :=
  ⟨48, ![6, 8, 12, 25, 26], ![78, 102, 150, 306, 318], 6544985/10^8, 213280409/10^8⟩
theorem cell9904_ok : cell9904.linearCheck = true ∨ cell9904.check = true :=
  Or.inr (by decide +kernel)

def cell9905 : QuadraticCell :=
  ⟨48, ![6, 8, 12, 25, 27], ![78, 102, 150, 306, 330], 6544985/10^8, 201544037/10^8⟩
theorem cell9905_ok : cell9905.linearCheck = true ∨ cell9905.check = true :=
  Or.inl (by decide +kernel)

def cell9906 : QuadraticCell :=
  ⟨48, ![6, 8, 13, 22, 22], ![78, 102, 162, 270, 270], 6544985/10^8, 302017979/10^8⟩
theorem cell9906_ok : cell9906.linearCheck = true ∨ cell9906.check = true :=
  Or.inl (by decide +kernel)

def cell9907 : QuadraticCell :=
  ⟨48, ![6, 8, 13, 22, 23], ![78, 102, 162, 270, 282], 6544985/10^8, 289089053/10^8⟩
theorem cell9907_ok : cell9907.linearCheck = true ∨ cell9907.check = true :=
  Or.inl (by decide +kernel)

def cell9908 : QuadraticCell :=
  ⟨48, ![6, 8, 13, 22, 24], ![78, 102, 162, 270, 294], 6544985/10^8, 276012688/10^8⟩
theorem cell9908_ok : cell9908.linearCheck = true ∨ cell9908.check = true :=
  Or.inr (by decide +kernel)

def cell9909 : QuadraticCell :=
  ⟨48, ![6, 8, 13, 23, 23], ![78, 102, 162, 282, 282], 6544985/10^8, 276174413/10^8⟩
theorem cell9909_ok : cell9909.linearCheck = true ∨ cell9909.check = true :=
  Or.inr (by decide +kernel)

def cell9910 : QuadraticCell :=
  ⟨48, ![6, 8, 13, 24, 27], ![78, 102, 162, 294, 330], 6544985/10^8, 212183890/10^8⟩
theorem cell9910_ok : cell9910.linearCheck = true ∨ cell9910.check = true :=
  Or.inl (by decide +kernel)

def cell9911 : QuadraticCell :=
  ⟨48, ![6, 8, 13, 25, 26], ![78, 102, 162, 306, 318], 6544985/10^8, 211307411/10^8⟩
theorem cell9911_ok : cell9911.linearCheck = true ∨ cell9911.check = true :=
  Or.inl (by decide +kernel)

def cell9912 : QuadraticCell :=
  ⟨48, ![6, 8, 13, 25, 27], ![78, 102, 162, 306, 330], 6544985/10^8, 199232824/10^8⟩
theorem cell9912_ok : cell9912.linearCheck = true ∨ cell9912.check = true :=
  Or.inl (by decide +kernel)

def cell9913 : QuadraticCell :=
  ⟨48, ![6, 8, 14, 22, 24], ![78, 102, 174, 270, 294], 6544985/10^8, 273254552/10^8⟩
theorem cell9913_ok : cell9913.linearCheck = true ∨ cell9913.check = true :=
  Or.inr (by decide +kernel)

def cell9914 : QuadraticCell :=
  ⟨48, ![6, 8, 14, 24, 27], ![78, 102, 174, 294, 330], 6544985/10^8, 209109002/10^8⟩
theorem cell9914_ok : cell9914.linearCheck = true ∨ cell9914.check = true :=
  Or.inl (by decide +kernel)

def cell9915 : QuadraticCell :=
  ⟨48, ![6, 8, 14, 25, 26], ![78, 102, 174, 306, 318], 6544985/10^8, 208433987/10^8⟩
theorem cell9915_ok : cell9915.linearCheck = true ∨ cell9915.check = true :=
  Or.inl (by decide +kernel)

def cell9916 : QuadraticCell :=
  ⟨48, ![6, 8, 14, 25, 27], ![78, 102, 174, 306, 330], 6544985/10^8, 196068755/10^8⟩
theorem cell9916_ok : cell9916.linearCheck = true ∨ cell9916.check = true :=
  Or.inl (by decide +kernel)

def cell9917 : QuadraticCell :=
  ⟨48, ![6, 8, 15, 24, 26], ![78, 102, 186, 294, 318], 6544985/10^8, 217753252/10^8⟩
theorem cell9917_ok : cell9917.linearCheck = true ∨ cell9917.check = true :=
  Or.inr (by decide +kernel)

def cell9918 : QuadraticCell :=
  ⟨48, ![6, 8, 15, 24, 27], ![78, 102, 186, 294, 330], 6544985/10^8, 205144249/10^8⟩
theorem cell9918_ok : cell9918.linearCheck = true ∨ cell9918.check = true :=
  Or.inl (by decide +kernel)

def cell9919 : QuadraticCell :=
  ⟨48, ![6, 8, 15, 25, 25], ![78, 102, 186, 306, 306], 6544985/10^8, 217649007/10^8⟩
theorem cell9919_ok : cell9919.linearCheck = true ∨ cell9919.check = true :=
  Or.inr (by decide +kernel)

def cell9920 : QuadraticCell :=
  ⟨48, ![6, 8, 15, 25, 26], ![78, 102, 186, 306, 318], 6544985/10^8, 204672628/10^8⟩
theorem cell9920_ok : cell9920.linearCheck = true ∨ cell9920.check = true :=
  Or.inl (by decide +kernel)

def cell9921 : QuadraticCell :=
  ⟨48, ![6, 8, 15, 25, 27], ![78, 102, 186, 306, 330], 6544985/10^8, 192065391/10^8⟩
theorem cell9921_ok : cell9921.linearCheck = true ∨ cell9921.check = true :=
  Or.inl (by decide +kernel)

def cell9922 : QuadraticCell :=
  ⟨48, ![6, 8, 15, 36, 38], ![78, 102, 186, 438, 462], 6544985/10^8, 213256728/10^8⟩
theorem cell9922_ok : cell9922.linearCheck = true ∨ cell9922.check = true :=
  Or.inr (by decide +kernel)

def cell9923 : QuadraticCell :=
  ⟨48, ![6, 8, 16, 24, 26], ![78, 102, 198, 294, 318], 6544985/10^8, 213097442/10^8⟩
theorem cell9923_ok : cell9923.linearCheck = true ∨ cell9923.check = true :=
  Or.inr (by decide +kernel)

def cell9924 : QuadraticCell :=
  ⟨48, ![6, 8, 16, 24, 27], ![78, 102, 198, 294, 330], 6544985/10^8, 200306942/10^8⟩
theorem cell9924_ok : cell9924.linearCheck = true ∨ cell9924.check = true :=
  Or.inl (by decide +kernel)

def cell9925 : QuadraticCell :=
  ⟨48, ![6, 8, 16, 25, 26], ![78, 102, 198, 306, 318], 6544985/10^8, 200039702/10^8⟩
theorem cell9925_ok : cell9925.linearCheck = true ∨ cell9925.check = true :=
  Or.inl (by decide +kernel)

def cell9926 : QuadraticCell :=
  ⟨48, ![6, 8, 16, 25, 27], ![78, 102, 198, 306, 330], 6544985/10^8, 187239896/10^8⟩
theorem cell9926_ok : cell9926.linearCheck = true ∨ cell9926.check = true :=
  Or.inl (by decide +kernel)

def cell9927 : QuadraticCell :=
  ⟨48, ![6, 8, 16, 36, 38], ![78, 102, 198, 438, 462], 6544985/10^8, 200568562/10^8⟩
theorem cell9927_ok : cell9927.linearCheck = true ∨ cell9927.check = true :=
  Or.inl (by decide +kernel)

def cell9928 : QuadraticCell :=
  ⟨48, ![6, 8, 16, 36, 39], ![78, 102, 198, 438, 474], 6544985/10^8, 213557169/10^8⟩
theorem cell9928_ok : cell9928.linearCheck = true ∨ cell9928.check = true :=
  Or.inr (by decide +kernel)

def cell9929 : QuadraticCell :=
  ⟨48, ![6, 8, 16, 37, 38], ![78, 102, 198, 450, 462], 6544985/10^8, 213530181/10^8⟩
theorem cell9929_ok : cell9929.linearCheck = true ∨ cell9929.check = true :=
  Or.inr (by decide +kernel)

def cell9930 : QuadraticCell :=
  ⟨48, ![6, 8, 17, 24, 26], ![78, 102, 210, 294, 318], 6544985/10^8, 207545986/10^8⟩
theorem cell9930_ok : cell9930.linearCheck = true ∨ cell9930.check = true :=
  Or.inl (by decide +kernel)

def cell9931 : QuadraticCell :=
  ⟨48, ![6, 8, 17, 24, 27], ![78, 102, 210, 294, 330], 6544985/10^8, 194618234/10^8⟩
theorem cell9931_ok : cell9931.linearCheck = true ∨ cell9931.check = true :=
  Or.inl (by decide +kernel)

def cell9932 : QuadraticCell :=
  ⟨48, ![6, 8, 17, 25, 26], ![78, 102, 210, 306, 318], 6544985/10^8, 194555395/10^8⟩
theorem cell9932_ok : cell9932.linearCheck = true ∨ cell9932.check = true :=
  Or.inl (by decide +kernel)

def cell9933 : QuadraticCell :=
  ⟨48, ![6, 8, 17, 25, 27], ![78, 102, 210, 306, 330], 6544985/10^8, 181612960/10^8⟩
theorem cell9933_ok : cell9933.linearCheck = true ∨ cell9933.check = true :=
  Or.inl (by decide +kernel)

def cell9934 : QuadraticCell :=
  ⟨48, ![6, 8, 17, 36, 38], ![78, 102, 210, 438, 462], 6544985/10^8, 188505742/10^8⟩
theorem cell9934_ok : cell9934.linearCheck = true ∨ cell9934.check = true :=
  Or.inl (by decide +kernel)

def cell9935 : QuadraticCell :=
  ⟨48, ![6, 8, 17, 36, 39], ![78, 102, 210, 438, 474], 6544985/10^8, 201451696/10^8⟩
theorem cell9935_ok : cell9935.linearCheck = true ∨ cell9935.check = true :=
  Or.inl (by decide +kernel)

def cell9936 : QuadraticCell :=
  ⟨48, ![6, 8, 17, 37, 38], ![78, 102, 210, 450, 462], 6544985/10^8, 201507931/10^8⟩
theorem cell9936_ok : cell9936.linearCheck = true ∨ cell9936.check = true :=
  Or.inl (by decide +kernel)

def cell9937 : QuadraticCell :=
  ⟨48, ![6, 8, 17, 37, 39], ![78, 102, 210, 450, 474], 6544985/10^8, 214439648/10^8⟩
theorem cell9937_ok : cell9937.linearCheck = true ∨ cell9937.check = true :=
  Or.inr (by decide +kernel)

def cell9938 : QuadraticCell :=
  ⟨48, ![6, 8, 17, 38, 38], ![78, 102, 210, 462, 462], 6544985/10^8, 214584737/10^8⟩
theorem cell9938_ok : cell9938.linearCheck = true ∨ cell9938.check = true :=
  Or.inr (by decide +kernel)

def cell9939 : QuadraticCell :=
  ⟨48, ![6, 8, 18, 38, 38], ![78, 102, 222, 462, 462], 6544985/10^8, 203526616/10^8⟩
theorem cell9939_ok : cell9939.linearCheck = true ∨ cell9939.check = true :=
  Or.inl (by decide +kernel)

def cell9940 : QuadraticCell :=
  ⟨48, ![6, 8, 19, 38, 38], ![78, 102, 234, 462, 462], 6544985/10^8, 193806576/10^8⟩
theorem cell9940_ok : cell9940.linearCheck = true ∨ cell9940.check = true :=
  Or.inl (by decide +kernel)

def cell9941 : QuadraticCell :=
  ⟨48, ![6, 8, 19, 38, 39], ![78, 102, 234, 462, 474], 6544985/10^8, 206559114/10^8⟩
theorem cell9941_ok : cell9941.linearCheck = true ∨ cell9941.check = true :=
  Or.inl (by decide +kernel)

def cell9942 : QuadraticCell :=
  ⟨48, ![6, 8, 20, 38, 40], ![78, 102, 246, 462, 486], 6544985/10^8, 210511096/10^8⟩
theorem cell9942_ok : cell9942.linearCheck = true ∨ cell9942.check = true :=
  Or.inl (by decide +kernel)

def cell9943 : QuadraticCell :=
  ⟨48, ![6, 8, 21, 38, 40], ![78, 102, 258, 462, 486], 6544985/10^8, 204074277/10^8⟩
theorem cell9943_ok : cell9943.linearCheck = true ∨ cell9943.check = true :=
  Or.inl (by decide +kernel)

def cell9944 : QuadraticCell :=
  ⟨48, ![6, 8, 21, 38, 41], ![78, 102, 258, 462, 498], 6544985/10^8, 215266449/10^8⟩
theorem cell9944_ok : cell9944.linearCheck = true ∨ cell9944.check = true :=
  Or.inr (by decide +kernel)

def cell9945 : QuadraticCell :=
  ⟨48, ![6, 8, 21, 39, 40], ![78, 102, 258, 474, 486], 6544985/10^8, 216610265/10^8⟩
theorem cell9945_ok : cell9945.linearCheck = true ∨ cell9945.check = true :=
  Or.inr (by decide +kernel)

def cell9946 : QuadraticCell :=
  ⟨48, ![6, 8, 22, 38, 40], ![78, 102, 270, 462, 486], 6544985/10^8, 199892919/10^8⟩
theorem cell9946_ok : cell9946.linearCheck = true ∨ cell9946.check = true :=
  Or.inl (by decide +kernel)

def cell9947 : QuadraticCell :=
  ⟨48, ![6, 8, 22, 38, 41], ![78, 102, 270, 462, 498], 6544985/10^8, 210663291/10^8⟩
theorem cell9947_ok : cell9947.linearCheck = true ∨ cell9947.check = true :=
  Or.inl (by decide +kernel)

def cell9948 : QuadraticCell :=
  ⟨48, ![6, 8, 22, 39, 40], ![78, 102, 270, 474, 486], 6544985/10^8, 212185187/10^8⟩
theorem cell9948_ok : cell9948.linearCheck = true ∨ cell9948.check = true :=
  Or.inl (by decide +kernel)

def cell9949 : QuadraticCell :=
  ⟨48, ![6, 8, 23, 38, 40], ![78, 102, 282, 462, 486], 6544985/10^8, 198182815/10^8⟩
theorem cell9949_ok : cell9949.linearCheck = true ∨ cell9949.check = true :=
  Or.inl (by decide +kernel)

def cell9950 : QuadraticCell :=
  ⟨48, ![6, 8, 23, 38, 41], ![78, 102, 282, 462, 498], 6544985/10^8, 208461737/10^8⟩
theorem cell9950_ok : cell9950.linearCheck = true ∨ cell9950.check = true :=
  Or.inl (by decide +kernel)

def cell9951 : QuadraticCell :=
  ⟨48, ![6, 8, 23, 39, 40], ![78, 102, 282, 474, 486], 6544985/10^8, 210168267/10^8⟩
theorem cell9951_ok : cell9951.linearCheck = true ∨ cell9951.check = true :=
  Or.inl (by decide +kernel)

def cell9952 : QuadraticCell :=
  ⟨48, ![6, 8, 24, 38, 40], ![78, 102, 294, 462, 486], 6544985/10^8, 199036947/10^8⟩
theorem cell9952_ok : cell9952.linearCheck = true ∨ cell9952.check = true :=
  Or.inl (by decide +kernel)

def cell9953 : QuadraticCell :=
  ⟨48, ![6, 8, 24, 38, 41], ![78, 102, 294, 462, 498], 6544985/10^8, 208775602/10^8⟩
theorem cell9953_ok : cell9953.linearCheck = true ∨ cell9953.check = true :=
  Or.inl (by decide +kernel)

def cell9954 : QuadraticCell :=
  ⟨48, ![6, 8, 24, 39, 40], ![78, 102, 294, 474, 486], 6544985/10^8, 210663290/10^8⟩
theorem cell9954_ok : cell9954.linearCheck = true ∨ cell9954.check = true :=
  Or.inl (by decide +kernel)

def cell9955 : QuadraticCell :=
  ⟨48, ![6, 8, 25, 38, 40], ![78, 102, 306, 462, 486], 6544985/10^8, 202408517/10^8⟩
theorem cell9955_ok : cell9955.linearCheck = true ∨ cell9955.check = true :=
  Or.inl (by decide +kernel)

def cell9956 : QuadraticCell :=
  ⟨48, ![6, 8, 25, 38, 41], ![78, 102, 306, 462, 498], 6544985/10^8, 211588399/10^8⟩
theorem cell9956_ok : cell9956.linearCheck = true ∨ cell9956.check = true :=
  Or.inl (by decide +kernel)

def cell9957 : QuadraticCell :=
  ⟨48, ![6, 8, 25, 39, 40], ![78, 102, 306, 474, 486], 6544985/10^8, 213644457/10^8⟩
theorem cell9957_ok : cell9957.linearCheck = true ∨ cell9957.check = true :=
  Or.inr (by decide +kernel)

def cell9958 : QuadraticCell :=
  ⟨48, ![6, 8, 26, 38, 38], ![78, 102, 318, 462, 462], 6544985/10^8, 188476175/10^8⟩
theorem cell9958_ok : cell9958.linearCheck = true ∨ cell9958.check = true :=
  Or.inl (by decide +kernel)

def cell9959 : QuadraticCell :=
  ⟨48, ![6, 8, 26, 38, 39], ![78, 102, 318, 462, 474], 6544985/10^8, 198675274/10^8⟩
theorem cell9959_ok : cell9959.linearCheck = true ∨ cell9959.check = true :=
  Or.inl (by decide +kernel)

def cell9960 : QuadraticCell :=
  ⟨48, ![6, 8, 26, 38, 40], ![78, 102, 318, 462, 486], 6544985/10^8, 208119614/10^8⟩
theorem cell9960_ok : cell9960.linearCheck = true ∨ cell9960.check = true :=
  Or.inl (by decide +kernel)

def cell9961 : QuadraticCell :=
  ⟨48, ![6, 8, 26, 38, 41], ![78, 102, 318, 462, 498], 6544985/10^8, 216756224/10^8⟩
theorem cell9961_ok : cell9961.linearCheck = true ∨ cell9961.check = true :=
  Or.inr (by decide +kernel)

def cell9962 : QuadraticCell :=
  ⟨48, ![6, 8, 26, 39, 39], ![78, 102, 318, 474, 474], 6544985/10^8, 209195282/10^8⟩
theorem cell9962_ok : cell9962.linearCheck = true ∨ cell9962.check = true :=
  Or.inl (by decide +kernel)

def cell9963 : QuadraticCell :=
  ⟨48, ![6, 8, 27, 38, 38], ![78, 102, 330, 462, 462], 6544985/10^8, 197138150/10^8⟩
theorem cell9963_ok : cell9963.linearCheck = true ∨ cell9963.check = true :=
  Or.inl (by decide +kernel)

def cell9964 : QuadraticCell :=
  ⟨48, ![6, 8, 27, 38, 39], ![78, 102, 330, 462, 474], 6544985/10^8, 206910721/10^8⟩
theorem cell9964_ok : cell9964.linearCheck = true ∨ cell9964.check = true :=
  Or.inl (by decide +kernel)

def cell9965 : QuadraticCell :=
  ⟨48, ![6, 8, 27, 38, 40], ![78, 102, 330, 462, 486], 6544985/10^8, 215891845/10^8⟩
theorem cell9965_ok : cell9965.linearCheck = true ∨ cell9965.check = true :=
  Or.inr (by decide +kernel)

def cell9966 : QuadraticCell :=
  ⟨48, ![6, 8, 28, 38, 38], ![78, 102, 342, 462, 462], 6544985/10^8, 207385775/10^8⟩
theorem cell9966_ok : cell9966.linearCheck = true ∨ cell9966.check = true :=
  Or.inl (by decide +kernel)

def cell9967 : QuadraticCell :=
  ⟨48, ![6, 8, 31, 40, 40], ![78, 102, 378, 486, 486], 6544985/10^8, 278853712/10^8⟩
theorem cell9967_ok : cell9967.linearCheck = true ∨ cell9967.check = true :=
  Or.inl (by decide +kernel)

def cell9968 : QuadraticCell :=
  ⟨48, ![6, 9, 9, 22, 22], ![78, 114, 114, 270, 270], 6544985/10^8, 305493322/10^8⟩
theorem cell9968_ok : cell9968.linearCheck = true ∨ cell9968.check = true :=
  Or.inl (by decide +kernel)

def cell9969 : QuadraticCell :=
  ⟨48, ![6, 9, 9, 22, 23], ![78, 114, 114, 270, 282], 6544985/10^8, 292415205/10^8⟩
theorem cell9969_ok : cell9969.linearCheck = true ∨ cell9969.check = true :=
  Or.inl (by decide +kernel)

def cell9970 : QuadraticCell :=
  ⟨48, ![6, 9, 9, 22, 24], ![78, 114, 114, 270, 294], 6544985/10^8, 279418662/10^8⟩
theorem cell9970_ok : cell9970.linearCheck = true ∨ cell9970.check = true :=
  Or.inl (by decide +kernel)

def cell9971 : QuadraticCell :=
  ⟨48, ![6, 9, 9, 23, 23], ![78, 114, 114, 282, 282], 6544985/10^8, 279337322/10^8⟩
theorem cell9971_ok : cell9971.linearCheck = true ∨ cell9971.check = true :=
  Or.inl (by decide +kernel)

def cell9972 : QuadraticCell :=
  ⟨48, ![6, 9, 10, 22, 22], ![78, 114, 126, 270, 270], 6544985/10^8, 307720733/10^8⟩
theorem cell9972_ok : cell9972.linearCheck = true ∨ cell9972.check = true :=
  Or.inl (by decide +kernel)

def cell9973 : QuadraticCell :=
  ⟨48, ![6, 9, 10, 22, 23], ![78, 114, 126, 270, 282], 6544985/10^8, 294665682/10^8⟩
theorem cell9973_ok : cell9973.linearCheck = true ∨ cell9973.check = true :=
  Or.inl (by decide +kernel)

def cell9974 : QuadraticCell :=
  ⟨48, ![6, 9, 10, 22, 24], ![78, 114, 126, 270, 294], 6544985/10^8, 281615752/10^8⟩
theorem cell9974_ok : cell9974.linearCheck = true ∨ cell9974.check = true :=
  Or.inl (by decide +kernel)

def cell9975 : QuadraticCell :=
  ⟨48, ![6, 9, 10, 22, 25], ![78, 114, 126, 270, 306], 6544985/10^8, 268811139/10^8⟩
theorem cell9975_ok : cell9975.linearCheck = true ∨ cell9975.check = true :=
  Or.inr (by decide +kernel)

def cell9976 : QuadraticCell :=
  ⟨48, ![6, 9, 10, 23, 23], ![78, 114, 126, 282, 282], 6544985/10^8, 281613006/10^8⟩
theorem cell9976_ok : cell9976.linearCheck = true ∨ cell9976.check = true :=
  Or.inl (by decide +kernel)

def cell9977 : QuadraticCell :=
  ⟨48, ![6, 9, 10, 24, 27], ![78, 114, 126, 294, 330], 6544985/10^8, 218998461/10^8⟩
theorem cell9977_ok : cell9977.linearCheck = true ∨ cell9977.check = true :=
  Or.inr (by decide +kernel)

def cell9978 : QuadraticCell :=
  ⟨48, ![6, 9, 10, 25, 26], ![78, 114, 126, 306, 318], 6544985/10^8, 217721439/10^8⟩
theorem cell9978_ok : cell9978.linearCheck = true ∨ cell9978.check = true :=
  Or.inr (by decide +kernel)

def cell9979 : QuadraticCell :=
  ⟨48, ![6, 9, 10, 25, 27], ![78, 114, 126, 306, 330], 6544985/10^8, 206383561/10^8⟩
theorem cell9979_ok : cell9979.linearCheck = true ∨ cell9979.check = true :=
  Or.inl (by decide +kernel)

def cell9980 : QuadraticCell :=
  ⟨48, ![6, 9, 11, 22, 22], ![78, 114, 138, 270, 270], 6544985/10^8, 308796909/10^8⟩
theorem cell9980_ok : cell9980.linearCheck = true ∨ cell9980.check = true :=
  Or.inl (by decide +kernel)

def cell9981 : QuadraticCell :=
  ⟨48, ![6, 9, 11, 22, 23], ![78, 114, 138, 270, 282], 6544985/10^8, 295789361/10^8⟩
theorem cell9981_ok : cell9981.linearCheck = true ∨ cell9981.check = true :=
  Or.inl (by decide +kernel)

def cell9982 : QuadraticCell :=
  ⟨48, ![6, 9, 11, 22, 24], ![78, 114, 138, 270, 294], 6544985/10^8, 282712304/10^8⟩
theorem cell9982_ok : cell9982.linearCheck = true ∨ cell9982.check = true :=
  Or.inl (by decide +kernel)

def cell9983 : QuadraticCell :=
  ⟨48, ![6, 9, 11, 22, 25], ![78, 114, 138, 270, 306], 6544985/10^8, 269795616/10^8⟩
theorem cell9983_ok : cell9983.linearCheck = true ∨ cell9983.check = true :=
  Or.inr (by decide +kernel)

def part0 : List QuadraticCell := [cell9600, cell9601, cell9602, cell9603, cell9604, cell9605, cell9606, cell9607, cell9608, cell9609, cell9610, cell9611]
theorem part0_ok (c : QuadraticCell) (h : c ∈ part0) : c.linearCheck = true ∨ c.check = true := by
  simp only [part0, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell9600_ok
  · exact cell9601_ok
  · exact cell9602_ok
  · exact cell9603_ok
  · exact cell9604_ok
  · exact cell9605_ok
  · exact cell9606_ok
  · exact cell9607_ok
  · exact cell9608_ok
  · exact cell9609_ok
  · exact cell9610_ok
  · exact cell9611_ok

def part1 : List QuadraticCell := [cell9612, cell9613, cell9614, cell9615, cell9616, cell9617, cell9618, cell9619, cell9620, cell9621, cell9622, cell9623]
theorem part1_ok (c : QuadraticCell) (h : c ∈ part1) : c.linearCheck = true ∨ c.check = true := by
  simp only [part1, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell9612_ok
  · exact cell9613_ok
  · exact cell9614_ok
  · exact cell9615_ok
  · exact cell9616_ok
  · exact cell9617_ok
  · exact cell9618_ok
  · exact cell9619_ok
  · exact cell9620_ok
  · exact cell9621_ok
  · exact cell9622_ok
  · exact cell9623_ok

def part2 : List QuadraticCell := [cell9624, cell9625, cell9626, cell9627, cell9628, cell9629, cell9630, cell9631, cell9632, cell9633, cell9634, cell9635]
theorem part2_ok (c : QuadraticCell) (h : c ∈ part2) : c.linearCheck = true ∨ c.check = true := by
  simp only [part2, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell9624_ok
  · exact cell9625_ok
  · exact cell9626_ok
  · exact cell9627_ok
  · exact cell9628_ok
  · exact cell9629_ok
  · exact cell9630_ok
  · exact cell9631_ok
  · exact cell9632_ok
  · exact cell9633_ok
  · exact cell9634_ok
  · exact cell9635_ok

def part3 : List QuadraticCell := [cell9636, cell9637, cell9638, cell9639, cell9640, cell9641, cell9642, cell9643, cell9644, cell9645, cell9646, cell9647]
theorem part3_ok (c : QuadraticCell) (h : c ∈ part3) : c.linearCheck = true ∨ c.check = true := by
  simp only [part3, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell9636_ok
  · exact cell9637_ok
  · exact cell9638_ok
  · exact cell9639_ok
  · exact cell9640_ok
  · exact cell9641_ok
  · exact cell9642_ok
  · exact cell9643_ok
  · exact cell9644_ok
  · exact cell9645_ok
  · exact cell9646_ok
  · exact cell9647_ok

def part4 : List QuadraticCell := [cell9648, cell9649, cell9650, cell9651, cell9652, cell9653, cell9654, cell9655, cell9656, cell9657, cell9658, cell9659]
theorem part4_ok (c : QuadraticCell) (h : c ∈ part4) : c.linearCheck = true ∨ c.check = true := by
  simp only [part4, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell9648_ok
  · exact cell9649_ok
  · exact cell9650_ok
  · exact cell9651_ok
  · exact cell9652_ok
  · exact cell9653_ok
  · exact cell9654_ok
  · exact cell9655_ok
  · exact cell9656_ok
  · exact cell9657_ok
  · exact cell9658_ok
  · exact cell9659_ok

def part5 : List QuadraticCell := [cell9660, cell9661, cell9662, cell9663, cell9664, cell9665, cell9666, cell9667, cell9668, cell9669, cell9670, cell9671]
theorem part5_ok (c : QuadraticCell) (h : c ∈ part5) : c.linearCheck = true ∨ c.check = true := by
  simp only [part5, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell9660_ok
  · exact cell9661_ok
  · exact cell9662_ok
  · exact cell9663_ok
  · exact cell9664_ok
  · exact cell9665_ok
  · exact cell9666_ok
  · exact cell9667_ok
  · exact cell9668_ok
  · exact cell9669_ok
  · exact cell9670_ok
  · exact cell9671_ok

def part6 : List QuadraticCell := [cell9672, cell9673, cell9674, cell9675, cell9676, cell9677, cell9678, cell9679, cell9680, cell9681, cell9682, cell9683]
theorem part6_ok (c : QuadraticCell) (h : c ∈ part6) : c.linearCheck = true ∨ c.check = true := by
  simp only [part6, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell9672_ok
  · exact cell9673_ok
  · exact cell9674_ok
  · exact cell9675_ok
  · exact cell9676_ok
  · exact cell9677_ok
  · exact cell9678_ok
  · exact cell9679_ok
  · exact cell9680_ok
  · exact cell9681_ok
  · exact cell9682_ok
  · exact cell9683_ok

def part7 : List QuadraticCell := [cell9684, cell9685, cell9686, cell9687, cell9688, cell9689, cell9690, cell9691, cell9692, cell9693, cell9694, cell9695]
theorem part7_ok (c : QuadraticCell) (h : c ∈ part7) : c.linearCheck = true ∨ c.check = true := by
  simp only [part7, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell9684_ok
  · exact cell9685_ok
  · exact cell9686_ok
  · exact cell9687_ok
  · exact cell9688_ok
  · exact cell9689_ok
  · exact cell9690_ok
  · exact cell9691_ok
  · exact cell9692_ok
  · exact cell9693_ok
  · exact cell9694_ok
  · exact cell9695_ok

def part8 : List QuadraticCell := [cell9696, cell9697, cell9698, cell9699, cell9700, cell9701, cell9702, cell9703, cell9704, cell9705, cell9706, cell9707]
theorem part8_ok (c : QuadraticCell) (h : c ∈ part8) : c.linearCheck = true ∨ c.check = true := by
  simp only [part8, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell9696_ok
  · exact cell9697_ok
  · exact cell9698_ok
  · exact cell9699_ok
  · exact cell9700_ok
  · exact cell9701_ok
  · exact cell9702_ok
  · exact cell9703_ok
  · exact cell9704_ok
  · exact cell9705_ok
  · exact cell9706_ok
  · exact cell9707_ok

def part9 : List QuadraticCell := [cell9708, cell9709, cell9710, cell9711, cell9712, cell9713, cell9714, cell9715, cell9716, cell9717, cell9718, cell9719]
theorem part9_ok (c : QuadraticCell) (h : c ∈ part9) : c.linearCheck = true ∨ c.check = true := by
  simp only [part9, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell9708_ok
  · exact cell9709_ok
  · exact cell9710_ok
  · exact cell9711_ok
  · exact cell9712_ok
  · exact cell9713_ok
  · exact cell9714_ok
  · exact cell9715_ok
  · exact cell9716_ok
  · exact cell9717_ok
  · exact cell9718_ok
  · exact cell9719_ok

def part10 : List QuadraticCell := [cell9720, cell9721, cell9722, cell9723, cell9724, cell9725, cell9726, cell9727, cell9728, cell9729, cell9730, cell9731]
theorem part10_ok (c : QuadraticCell) (h : c ∈ part10) : c.linearCheck = true ∨ c.check = true := by
  simp only [part10, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell9720_ok
  · exact cell9721_ok
  · exact cell9722_ok
  · exact cell9723_ok
  · exact cell9724_ok
  · exact cell9725_ok
  · exact cell9726_ok
  · exact cell9727_ok
  · exact cell9728_ok
  · exact cell9729_ok
  · exact cell9730_ok
  · exact cell9731_ok

def part11 : List QuadraticCell := [cell9732, cell9733, cell9734, cell9735, cell9736, cell9737, cell9738, cell9739, cell9740, cell9741, cell9742, cell9743]
theorem part11_ok (c : QuadraticCell) (h : c ∈ part11) : c.linearCheck = true ∨ c.check = true := by
  simp only [part11, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell9732_ok
  · exact cell9733_ok
  · exact cell9734_ok
  · exact cell9735_ok
  · exact cell9736_ok
  · exact cell9737_ok
  · exact cell9738_ok
  · exact cell9739_ok
  · exact cell9740_ok
  · exact cell9741_ok
  · exact cell9742_ok
  · exact cell9743_ok

def part12 : List QuadraticCell := [cell9744, cell9745, cell9746, cell9747, cell9748, cell9749, cell9750, cell9751, cell9752, cell9753, cell9754, cell9755]
theorem part12_ok (c : QuadraticCell) (h : c ∈ part12) : c.linearCheck = true ∨ c.check = true := by
  simp only [part12, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell9744_ok
  · exact cell9745_ok
  · exact cell9746_ok
  · exact cell9747_ok
  · exact cell9748_ok
  · exact cell9749_ok
  · exact cell9750_ok
  · exact cell9751_ok
  · exact cell9752_ok
  · exact cell9753_ok
  · exact cell9754_ok
  · exact cell9755_ok

def part13 : List QuadraticCell := [cell9756, cell9757, cell9758, cell9759, cell9760, cell9761, cell9762, cell9763, cell9764, cell9765, cell9766, cell9767]
theorem part13_ok (c : QuadraticCell) (h : c ∈ part13) : c.linearCheck = true ∨ c.check = true := by
  simp only [part13, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell9756_ok
  · exact cell9757_ok
  · exact cell9758_ok
  · exact cell9759_ok
  · exact cell9760_ok
  · exact cell9761_ok
  · exact cell9762_ok
  · exact cell9763_ok
  · exact cell9764_ok
  · exact cell9765_ok
  · exact cell9766_ok
  · exact cell9767_ok

def part14 : List QuadraticCell := [cell9768, cell9769, cell9770, cell9771, cell9772, cell9773, cell9774, cell9775, cell9776, cell9777, cell9778, cell9779]
theorem part14_ok (c : QuadraticCell) (h : c ∈ part14) : c.linearCheck = true ∨ c.check = true := by
  simp only [part14, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell9768_ok
  · exact cell9769_ok
  · exact cell9770_ok
  · exact cell9771_ok
  · exact cell9772_ok
  · exact cell9773_ok
  · exact cell9774_ok
  · exact cell9775_ok
  · exact cell9776_ok
  · exact cell9777_ok
  · exact cell9778_ok
  · exact cell9779_ok

def part15 : List QuadraticCell := [cell9780, cell9781, cell9782, cell9783, cell9784, cell9785, cell9786, cell9787, cell9788, cell9789, cell9790, cell9791]
theorem part15_ok (c : QuadraticCell) (h : c ∈ part15) : c.linearCheck = true ∨ c.check = true := by
  simp only [part15, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell9780_ok
  · exact cell9781_ok
  · exact cell9782_ok
  · exact cell9783_ok
  · exact cell9784_ok
  · exact cell9785_ok
  · exact cell9786_ok
  · exact cell9787_ok
  · exact cell9788_ok
  · exact cell9789_ok
  · exact cell9790_ok
  · exact cell9791_ok

def part16 : List QuadraticCell := [cell9792, cell9793, cell9794, cell9795, cell9796, cell9797, cell9798, cell9799, cell9800, cell9801, cell9802, cell9803]
theorem part16_ok (c : QuadraticCell) (h : c ∈ part16) : c.linearCheck = true ∨ c.check = true := by
  simp only [part16, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell9792_ok
  · exact cell9793_ok
  · exact cell9794_ok
  · exact cell9795_ok
  · exact cell9796_ok
  · exact cell9797_ok
  · exact cell9798_ok
  · exact cell9799_ok
  · exact cell9800_ok
  · exact cell9801_ok
  · exact cell9802_ok
  · exact cell9803_ok

def part17 : List QuadraticCell := [cell9804, cell9805, cell9806, cell9807, cell9808, cell9809, cell9810, cell9811, cell9812, cell9813, cell9814, cell9815]
theorem part17_ok (c : QuadraticCell) (h : c ∈ part17) : c.linearCheck = true ∨ c.check = true := by
  simp only [part17, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell9804_ok
  · exact cell9805_ok
  · exact cell9806_ok
  · exact cell9807_ok
  · exact cell9808_ok
  · exact cell9809_ok
  · exact cell9810_ok
  · exact cell9811_ok
  · exact cell9812_ok
  · exact cell9813_ok
  · exact cell9814_ok
  · exact cell9815_ok

def part18 : List QuadraticCell := [cell9816, cell9817, cell9818, cell9819, cell9820, cell9821, cell9822, cell9823, cell9824, cell9825, cell9826, cell9827]
theorem part18_ok (c : QuadraticCell) (h : c ∈ part18) : c.linearCheck = true ∨ c.check = true := by
  simp only [part18, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell9816_ok
  · exact cell9817_ok
  · exact cell9818_ok
  · exact cell9819_ok
  · exact cell9820_ok
  · exact cell9821_ok
  · exact cell9822_ok
  · exact cell9823_ok
  · exact cell9824_ok
  · exact cell9825_ok
  · exact cell9826_ok
  · exact cell9827_ok

def part19 : List QuadraticCell := [cell9828, cell9829, cell9830, cell9831, cell9832, cell9833, cell9834, cell9835, cell9836, cell9837, cell9838, cell9839]
theorem part19_ok (c : QuadraticCell) (h : c ∈ part19) : c.linearCheck = true ∨ c.check = true := by
  simp only [part19, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell9828_ok
  · exact cell9829_ok
  · exact cell9830_ok
  · exact cell9831_ok
  · exact cell9832_ok
  · exact cell9833_ok
  · exact cell9834_ok
  · exact cell9835_ok
  · exact cell9836_ok
  · exact cell9837_ok
  · exact cell9838_ok
  · exact cell9839_ok

def part20 : List QuadraticCell := [cell9840, cell9841, cell9842, cell9843, cell9844, cell9845, cell9846, cell9847, cell9848, cell9849, cell9850, cell9851]
theorem part20_ok (c : QuadraticCell) (h : c ∈ part20) : c.linearCheck = true ∨ c.check = true := by
  simp only [part20, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell9840_ok
  · exact cell9841_ok
  · exact cell9842_ok
  · exact cell9843_ok
  · exact cell9844_ok
  · exact cell9845_ok
  · exact cell9846_ok
  · exact cell9847_ok
  · exact cell9848_ok
  · exact cell9849_ok
  · exact cell9850_ok
  · exact cell9851_ok

def part21 : List QuadraticCell := [cell9852, cell9853, cell9854, cell9855, cell9856, cell9857, cell9858, cell9859, cell9860, cell9861, cell9862, cell9863]
theorem part21_ok (c : QuadraticCell) (h : c ∈ part21) : c.linearCheck = true ∨ c.check = true := by
  simp only [part21, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell9852_ok
  · exact cell9853_ok
  · exact cell9854_ok
  · exact cell9855_ok
  · exact cell9856_ok
  · exact cell9857_ok
  · exact cell9858_ok
  · exact cell9859_ok
  · exact cell9860_ok
  · exact cell9861_ok
  · exact cell9862_ok
  · exact cell9863_ok

def part22 : List QuadraticCell := [cell9864, cell9865, cell9866, cell9867, cell9868, cell9869, cell9870, cell9871, cell9872, cell9873, cell9874, cell9875]
theorem part22_ok (c : QuadraticCell) (h : c ∈ part22) : c.linearCheck = true ∨ c.check = true := by
  simp only [part22, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell9864_ok
  · exact cell9865_ok
  · exact cell9866_ok
  · exact cell9867_ok
  · exact cell9868_ok
  · exact cell9869_ok
  · exact cell9870_ok
  · exact cell9871_ok
  · exact cell9872_ok
  · exact cell9873_ok
  · exact cell9874_ok
  · exact cell9875_ok

def part23 : List QuadraticCell := [cell9876, cell9877, cell9878, cell9879, cell9880, cell9881, cell9882, cell9883, cell9884, cell9885, cell9886, cell9887]
theorem part23_ok (c : QuadraticCell) (h : c ∈ part23) : c.linearCheck = true ∨ c.check = true := by
  simp only [part23, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell9876_ok
  · exact cell9877_ok
  · exact cell9878_ok
  · exact cell9879_ok
  · exact cell9880_ok
  · exact cell9881_ok
  · exact cell9882_ok
  · exact cell9883_ok
  · exact cell9884_ok
  · exact cell9885_ok
  · exact cell9886_ok
  · exact cell9887_ok

def part24 : List QuadraticCell := [cell9888, cell9889, cell9890, cell9891, cell9892, cell9893, cell9894, cell9895, cell9896, cell9897, cell9898, cell9899]
theorem part24_ok (c : QuadraticCell) (h : c ∈ part24) : c.linearCheck = true ∨ c.check = true := by
  simp only [part24, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell9888_ok
  · exact cell9889_ok
  · exact cell9890_ok
  · exact cell9891_ok
  · exact cell9892_ok
  · exact cell9893_ok
  · exact cell9894_ok
  · exact cell9895_ok
  · exact cell9896_ok
  · exact cell9897_ok
  · exact cell9898_ok
  · exact cell9899_ok

def part25 : List QuadraticCell := [cell9900, cell9901, cell9902, cell9903, cell9904, cell9905, cell9906, cell9907, cell9908, cell9909, cell9910, cell9911]
theorem part25_ok (c : QuadraticCell) (h : c ∈ part25) : c.linearCheck = true ∨ c.check = true := by
  simp only [part25, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell9900_ok
  · exact cell9901_ok
  · exact cell9902_ok
  · exact cell9903_ok
  · exact cell9904_ok
  · exact cell9905_ok
  · exact cell9906_ok
  · exact cell9907_ok
  · exact cell9908_ok
  · exact cell9909_ok
  · exact cell9910_ok
  · exact cell9911_ok

def part26 : List QuadraticCell := [cell9912, cell9913, cell9914, cell9915, cell9916, cell9917, cell9918, cell9919, cell9920, cell9921, cell9922, cell9923]
theorem part26_ok (c : QuadraticCell) (h : c ∈ part26) : c.linearCheck = true ∨ c.check = true := by
  simp only [part26, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell9912_ok
  · exact cell9913_ok
  · exact cell9914_ok
  · exact cell9915_ok
  · exact cell9916_ok
  · exact cell9917_ok
  · exact cell9918_ok
  · exact cell9919_ok
  · exact cell9920_ok
  · exact cell9921_ok
  · exact cell9922_ok
  · exact cell9923_ok

def part27 : List QuadraticCell := [cell9924, cell9925, cell9926, cell9927, cell9928, cell9929, cell9930, cell9931, cell9932, cell9933, cell9934, cell9935]
theorem part27_ok (c : QuadraticCell) (h : c ∈ part27) : c.linearCheck = true ∨ c.check = true := by
  simp only [part27, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell9924_ok
  · exact cell9925_ok
  · exact cell9926_ok
  · exact cell9927_ok
  · exact cell9928_ok
  · exact cell9929_ok
  · exact cell9930_ok
  · exact cell9931_ok
  · exact cell9932_ok
  · exact cell9933_ok
  · exact cell9934_ok
  · exact cell9935_ok

def part28 : List QuadraticCell := [cell9936, cell9937, cell9938, cell9939, cell9940, cell9941, cell9942, cell9943, cell9944, cell9945, cell9946, cell9947]
theorem part28_ok (c : QuadraticCell) (h : c ∈ part28) : c.linearCheck = true ∨ c.check = true := by
  simp only [part28, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell9936_ok
  · exact cell9937_ok
  · exact cell9938_ok
  · exact cell9939_ok
  · exact cell9940_ok
  · exact cell9941_ok
  · exact cell9942_ok
  · exact cell9943_ok
  · exact cell9944_ok
  · exact cell9945_ok
  · exact cell9946_ok
  · exact cell9947_ok

def part29 : List QuadraticCell := [cell9948, cell9949, cell9950, cell9951, cell9952, cell9953, cell9954, cell9955, cell9956, cell9957, cell9958, cell9959]
theorem part29_ok (c : QuadraticCell) (h : c ∈ part29) : c.linearCheck = true ∨ c.check = true := by
  simp only [part29, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell9948_ok
  · exact cell9949_ok
  · exact cell9950_ok
  · exact cell9951_ok
  · exact cell9952_ok
  · exact cell9953_ok
  · exact cell9954_ok
  · exact cell9955_ok
  · exact cell9956_ok
  · exact cell9957_ok
  · exact cell9958_ok
  · exact cell9959_ok

def part30 : List QuadraticCell := [cell9960, cell9961, cell9962, cell9963, cell9964, cell9965, cell9966, cell9967, cell9968, cell9969, cell9970, cell9971]
theorem part30_ok (c : QuadraticCell) (h : c ∈ part30) : c.linearCheck = true ∨ c.check = true := by
  simp only [part30, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell9960_ok
  · exact cell9961_ok
  · exact cell9962_ok
  · exact cell9963_ok
  · exact cell9964_ok
  · exact cell9965_ok
  · exact cell9966_ok
  · exact cell9967_ok
  · exact cell9968_ok
  · exact cell9969_ok
  · exact cell9970_ok
  · exact cell9971_ok

def part31 : List QuadraticCell := [cell9972, cell9973, cell9974, cell9975, cell9976, cell9977, cell9978, cell9979, cell9980, cell9981, cell9982, cell9983]
theorem part31_ok (c : QuadraticCell) (h : c ∈ part31) : c.linearCheck = true ∨ c.check = true := by
  simp only [part31, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell9972_ok
  · exact cell9973_ok
  · exact cell9974_ok
  · exact cell9975_ok
  · exact cell9976_ok
  · exact cell9977_ok
  · exact cell9978_ok
  · exact cell9979_ok
  · exact cell9980_ok
  · exact cell9981_ok
  · exact cell9982_ok
  · exact cell9983_ok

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
end Profiles48_9600_9984
end QatlibOpenQuestions.MUB6.TaoPhaseGrid

#print axioms QatlibOpenQuestions.MUB6.TaoPhaseGrid.Profiles48_9600_9984.all_physical
