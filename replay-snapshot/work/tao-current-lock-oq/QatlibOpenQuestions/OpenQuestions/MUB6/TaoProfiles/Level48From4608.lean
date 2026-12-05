module

public import QatlibOpenQuestions.OpenQuestions.MUB6.TaoLinearCells
import Lean.Util.CollectAxioms

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace QatlibOpenQuestions.MUB6.TaoPhaseGrid
namespace Profiles48_4608_4992

def cell4608 : QuadraticCell :=
  ⟨48, ![1, 12, 15, 17, 23], ![18, 150, 186, 210, 282], 6544985/10^8, 291288919/10^8⟩
theorem cell4608_ok : cell4608.linearCheck = true ∨ cell4608.check = true :=
  Or.inl (by decide +kernel)

def cell4609 : QuadraticCell :=
  ⟨48, ![1, 12, 15, 17, 24], ![18, 150, 186, 210, 294], 6544985/10^8, 278235676/10^8⟩
theorem cell4609_ok : cell4609.linearCheck = true ∨ cell4609.check = true :=
  Or.inl (by decide +kernel)

def cell4610 : QuadraticCell :=
  ⟨48, ![1, 12, 15, 18, 22], ![18, 150, 186, 222, 270], 6544985/10^8, 295567464/10^8⟩
theorem cell4610_ok : cell4610.linearCheck = true ∨ cell4610.check = true :=
  Or.inl (by decide +kernel)

def cell4611 : QuadraticCell :=
  ⟨48, ![1, 12, 15, 18, 23], ![18, 150, 186, 222, 282], 6544985/10^8, 282813013/10^8⟩
theorem cell4611_ok : cell4611.linearCheck = true ∨ cell4611.check = true :=
  Or.inl (by decide +kernel)

def cell4612 : QuadraticCell :=
  ⟨48, ![1, 12, 15, 19, 22], ![18, 150, 186, 234, 270], 6544985/10^8, 286065928/10^8⟩
theorem cell4612_ok : cell4612.linearCheck = true ∨ cell4612.check = true :=
  Or.inl (by decide +kernel)

def cell4613 : QuadraticCell :=
  ⟨48, ![1, 12, 15, 19, 23], ![18, 150, 186, 234, 282], 6544985/10^8, 273410220/10^8⟩
theorem cell4613_ok : cell4613.linearCheck = true ∨ cell4613.check = true :=
  Or.inr (by decide +kernel)

def cell4614 : QuadraticCell :=
  ⟨48, ![1, 12, 15, 20, 20], ![18, 150, 186, 246, 246], 6544985/10^8, 299163322/10^8⟩
theorem cell4614_ok : cell4614.linearCheck = true ∨ cell4614.check = true :=
  Or.inl (by decide +kernel)

def cell4615 : QuadraticCell :=
  ⟨48, ![1, 12, 15, 20, 21], ![18, 150, 186, 246, 258], 6544985/10^8, 287752913/10^8⟩
theorem cell4615_ok : cell4615.linearCheck = true ∨ cell4615.check = true :=
  Or.inl (by decide +kernel)

def cell4616 : QuadraticCell :=
  ⟨48, ![1, 12, 15, 21, 21], ![18, 150, 186, 258, 258], 6544985/10^8, 276490489/10^8⟩
theorem cell4616_ok : cell4616.linearCheck = true ∨ cell4616.check = true :=
  Or.inr (by decide +kernel)

def cell4617 : QuadraticCell :=
  ⟨48, ![1, 12, 15, 40, 42], ![18, 150, 186, 486, 510], 6544985/10^8, 284429404/10^8⟩
theorem cell4617_ok : cell4617.linearCheck = true ∨ cell4617.check = true :=
  Or.inl (by decide +kernel)

def cell4618 : QuadraticCell :=
  ⟨48, ![1, 12, 15, 40, 43], ![18, 150, 186, 486, 522], 6544985/10^8, 294521056/10^8⟩
theorem cell4618_ok : cell4618.linearCheck = true ∨ cell4618.check = true :=
  Or.inl (by decide +kernel)

def cell4619 : QuadraticCell :=
  ⟨48, ![1, 12, 15, 41, 41], ![18, 150, 186, 498, 498], 6544985/10^8, 285265261/10^8⟩
theorem cell4619_ok : cell4619.linearCheck = true ∨ cell4619.check = true :=
  Or.inl (by decide +kernel)

def cell4620 : QuadraticCell :=
  ⟨48, ![1, 12, 15, 41, 42], ![18, 150, 186, 498, 510], 6544985/10^8, 296304121/10^8⟩
theorem cell4620_ok : cell4620.linearCheck = true ∨ cell4620.check = true :=
  Or.inl (by decide +kernel)

def cell4621 : QuadraticCell :=
  ⟨48, ![1, 12, 15, 41, 43], ![18, 150, 186, 498, 522], 6544985/10^8, 306544032/10^8⟩
theorem cell4621_ok : cell4621.linearCheck = true ∨ cell4621.check = true :=
  Or.inl (by decide +kernel)

def cell4622 : QuadraticCell :=
  ⟨48, ![1, 12, 16, 16, 22], ![18, 150, 198, 198, 270], 6544985/10^8, 305608233/10^8⟩
theorem cell4622_ok : cell4622.linearCheck = true ∨ cell4622.check = true :=
  Or.inl (by decide +kernel)

def cell4623 : QuadraticCell :=
  ⟨48, ![1, 12, 16, 16, 23], ![18, 150, 198, 198, 282], 6544985/10^8, 292770084/10^8⟩
theorem cell4623_ok : cell4623.linearCheck = true ∨ cell4623.check = true :=
  Or.inl (by decide +kernel)

def cell4624 : QuadraticCell :=
  ⟨48, ![1, 12, 16, 16, 24], ![18, 150, 198, 198, 294], 6544985/10^8, 279719432/10^8⟩
theorem cell4624_ok : cell4624.linearCheck = true ∨ cell4624.check = true :=
  Or.inl (by decide +kernel)

def cell4625 : QuadraticCell :=
  ⟨48, ![1, 12, 16, 16, 29], ![18, 150, 198, 198, 354], 6544985/10^8, 219716762/10^8⟩
theorem cell4625_ok : cell4625.linearCheck = true ∨ cell4625.check = true :=
  Or.inr (by decide +kernel)

def cell4626 : QuadraticCell :=
  ⟨48, ![1, 12, 16, 17, 22], ![18, 150, 198, 210, 270], 6544985/10^8, 298454245/10^8⟩
theorem cell4626_ok : cell4626.linearCheck = true ∨ cell4626.check = true :=
  Or.inl (by decide +kernel)

def cell4627 : QuadraticCell :=
  ⟨48, ![1, 12, 16, 17, 23], ![18, 150, 198, 210, 282], 6544985/10^8, 285718117/10^8⟩
theorem cell4627_ok : cell4627.linearCheck = true ∨ cell4627.check = true :=
  Or.inl (by decide +kernel)

def cell4628 : QuadraticCell :=
  ⟨48, ![1, 12, 16, 17, 24], ![18, 150, 198, 210, 294], 6544985/10^8, 272711940/10^8⟩
theorem cell4628_ok : cell4628.linearCheck = true ∨ cell4628.check = true :=
  Or.inr (by decide +kernel)

def cell4629 : QuadraticCell :=
  ⟨48, ![1, 12, 16, 17, 28], ![18, 150, 198, 210, 342], 6544985/10^8, 222454918/10^8⟩
theorem cell4629_ok : cell4629.linearCheck = true ∨ cell4629.check = true :=
  Or.inr (by decide +kernel)

def cell4630 : QuadraticCell :=
  ⟨48, ![1, 12, 16, 17, 29], ![18, 150, 198, 210, 354], 6544985/10^8, 211753613/10^8⟩
theorem cell4630_ok : cell4630.linearCheck = true ∨ cell4630.check = true :=
  Or.inl (by decide +kernel)

def cell4631 : QuadraticCell :=
  ⟨48, ![1, 12, 16, 19, 27], ![18, 150, 198, 234, 330], 6544985/10^8, 216923435/10^8⟩
theorem cell4631_ok : cell4631.linearCheck = true ∨ cell4631.check = true :=
  Or.inr (by decide +kernel)

def cell4632 : QuadraticCell :=
  ⟨48, ![1, 12, 16, 20, 26], ![18, 150, 198, 246, 318], 6544985/10^8, 219918675/10^8⟩
theorem cell4632_ok : cell4632.linearCheck = true ∨ cell4632.check = true :=
  Or.inr (by decide +kernel)

def cell4633 : QuadraticCell :=
  ⟨48, ![1, 12, 16, 20, 27], ![18, 150, 198, 246, 330], 6544985/10^8, 207040335/10^8⟩
theorem cell4633_ok : cell4633.linearCheck = true ∨ cell4633.check = true :=
  Or.inl (by decide +kernel)

def cell4634 : QuadraticCell :=
  ⟨48, ![1, 12, 16, 21, 26], ![18, 150, 198, 258, 318], 6544985/10^8, 209367603/10^8⟩
theorem cell4634_ok : cell4634.linearCheck = true ∨ cell4634.check = true :=
  Or.inl (by decide +kernel)

def cell4635 : QuadraticCell :=
  ⟨48, ![1, 12, 16, 21, 27], ![18, 150, 198, 258, 330], 6544985/10^8, 196413457/10^8⟩
theorem cell4635_ok : cell4635.linearCheck = true ∨ cell4635.check = true :=
  Or.inl (by decide +kernel)

def cell4636 : QuadraticCell :=
  ⟨48, ![1, 12, 16, 40, 43], ![18, 150, 198, 486, 522], 6544985/10^8, 281983096/10^8⟩
theorem cell4636_ok : cell4636.linearCheck = true ∨ cell4636.check = true :=
  Or.inl (by decide +kernel)

def cell4637 : QuadraticCell :=
  ⟨48, ![1, 12, 16, 41, 42], ![18, 150, 198, 498, 510], 6544985/10^8, 283804201/10^8⟩
theorem cell4637_ok : cell4637.linearCheck = true ∨ cell4637.check = true :=
  Or.inl (by decide +kernel)

def cell4638 : QuadraticCell :=
  ⟨48, ![1, 12, 16, 41, 43], ![18, 150, 198, 498, 522], 6544985/10^8, 293941796/10^8⟩
theorem cell4638_ok : cell4638.linearCheck = true ∨ cell4638.check = true :=
  Or.inl (by decide +kernel)

def cell4639 : QuadraticCell :=
  ⟨48, ![1, 12, 17, 17, 22], ![18, 150, 210, 210, 270], 6544985/10^8, 291711649/10^8⟩
theorem cell4639_ok : cell4639.linearCheck = true ∨ cell4639.check = true :=
  Or.inl (by decide +kernel)

def cell4640 : QuadraticCell :=
  ⟨48, ![1, 12, 17, 17, 23], ![18, 150, 210, 210, 282], 6544985/10^8, 279101359/10^8⟩
theorem cell4640_ok : cell4640.linearCheck = true ∨ cell4640.check = true :=
  Or.inl (by decide +kernel)

def cell4641 : QuadraticCell :=
  ⟨48, ![1, 12, 17, 17, 28], ![18, 150, 210, 210, 342], 6544985/10^8, 215389259/10^8⟩
theorem cell4641_ok : cell4641.linearCheck = true ∨ cell4641.check = true :=
  Or.inr (by decide +kernel)

def cell4642 : QuadraticCell :=
  ⟨48, ![1, 12, 17, 17, 29], ![18, 150, 210, 210, 354], 6544985/10^8, 204318220/10^8⟩
theorem cell4642_ok : cell4642.linearCheck = true ∨ cell4642.check = true :=
  Or.inl (by decide +kernel)

def cell4643 : QuadraticCell :=
  ⟨48, ![1, 12, 17, 18, 27], ![18, 150, 210, 222, 330], 6544985/10^8, 219721950/10^8⟩
theorem cell4643_ok : cell4643.linearCheck = true ∨ cell4643.check = true :=
  Or.inr (by decide +kernel)

def cell4644 : QuadraticCell :=
  ⟨48, ![1, 12, 17, 19, 27], ![18, 150, 210, 234, 330], 6544985/10^8, 211156993/10^8⟩
theorem cell4644_ok : cell4644.linearCheck = true ∨ cell4644.check = true :=
  Or.inl (by decide +kernel)

def cell4645 : QuadraticCell :=
  ⟨48, ![1, 12, 17, 20, 26], ![18, 150, 210, 246, 318], 6544985/10^8, 214763381/10^8⟩
theorem cell4645_ok : cell4645.linearCheck = true ∨ cell4645.check = true :=
  Or.inr (by decide +kernel)

def cell4646 : QuadraticCell :=
  ⟨48, ![1, 12, 17, 20, 27], ![18, 150, 210, 246, 330], 6544985/10^8, 201775509/10^8⟩
theorem cell4646_ok : cell4646.linearCheck = true ∨ cell4646.check = true :=
  Or.inl (by decide +kernel)

def cell4647 : QuadraticCell :=
  ⟨48, ![1, 12, 17, 21, 26], ![18, 150, 210, 258, 318], 6544985/10^8, 204671049/10^8⟩
theorem cell4647_ok : cell4647.linearCheck = true ∨ cell4647.check = true :=
  Or.inl (by decide +kernel)

def cell4648 : QuadraticCell :=
  ⟨48, ![1, 12, 17, 21, 27], ![18, 150, 210, 258, 330], 6544985/10^8, 191630531/10^8⟩
theorem cell4648_ok : cell4648.linearCheck = true ∨ cell4648.check = true :=
  Or.inl (by decide +kernel)

def cell4649 : QuadraticCell :=
  ⟨48, ![1, 12, 17, 41, 43], ![18, 150, 210, 498, 522], 6544985/10^8, 281983096/10^8⟩
theorem cell4649_ok : cell4649.linearCheck = true ∨ cell4649.check = true :=
  Or.inl (by decide +kernel)

def cell4650 : QuadraticCell :=
  ⟨48, ![1, 12, 18, 18, 27], ![18, 150, 222, 222, 330], 6544985/10^8, 212546669/10^8⟩
theorem cell4650_ok : cell4650.linearCheck = true ∨ cell4650.check = true :=
  Or.inr (by decide +kernel)

def cell4651 : QuadraticCell :=
  ⟨48, ![1, 12, 18, 19, 26], ![18, 150, 222, 234, 318], 6544985/10^8, 217513732/10^8⟩
theorem cell4651_ok : cell4651.linearCheck = true ∨ cell4651.check = true :=
  Or.inr (by decide +kernel)

def cell4652 : QuadraticCell :=
  ⟨48, ![1, 12, 18, 19, 27], ![18, 150, 222, 234, 330], 6544985/10^8, 204511380/10^8⟩
theorem cell4652_ok : cell4652.linearCheck = true ∨ cell4652.check = true :=
  Or.inl (by decide +kernel)

def cell4653 : QuadraticCell :=
  ⟨48, ![1, 12, 19, 19, 26], ![18, 150, 234, 234, 318], 6544985/10^8, 210076520/10^8⟩
theorem cell4653_ok : cell4653.linearCheck = true ∨ cell4653.check = true :=
  Or.inl (by decide +kernel)

def cell4654 : QuadraticCell :=
  ⟨48, ![1, 12, 19, 19, 27], ![18, 150, 234, 234, 330], 6544985/10^8, 197017583/10^8⟩
theorem cell4654_ok : cell4654.linearCheck = true ∨ cell4654.check = true :=
  Or.inl (by decide +kernel)

def cell4655 : QuadraticCell :=
  ⟨48, ![1, 12, 30, 32, 38], ![18, 150, 366, 390, 462], 6544985/10^8, 180449402/10^8⟩
theorem cell4655_ok : cell4655.linearCheck = true ∨ cell4655.check = true :=
  Or.inl (by decide +kernel)

def cell4656 : QuadraticCell :=
  ⟨48, ![1, 12, 30, 32, 39], ![18, 150, 366, 390, 474], 6544985/10^8, 184587420/10^8⟩
theorem cell4656_ok : cell4656.linearCheck = true ∨ cell4656.check = true :=
  Or.inl (by decide +kernel)

def cell4657 : QuadraticCell :=
  ⟨48, ![1, 12, 30, 32, 40], ![18, 150, 366, 390, 486], 6544985/10^8, 187936160/10^8⟩
theorem cell4657_ok : cell4657.linearCheck = true ∨ cell4657.check = true :=
  Or.inl (by decide +kernel)

def cell4658 : QuadraticCell :=
  ⟨48, ![1, 12, 30, 32, 41], ![18, 150, 366, 390, 498], 6544985/10^8, 190481224/10^8⟩
theorem cell4658_ok : cell4658.linearCheck = true ∨ cell4658.check = true :=
  Or.inl (by decide +kernel)

def cell4659 : QuadraticCell :=
  ⟨48, ![1, 12, 30, 32, 42], ![18, 150, 366, 390, 510], 6544985/10^8, 192211666/10^8⟩
theorem cell4659_ok : cell4659.linearCheck = true ∨ cell4659.check = true :=
  Or.inl (by decide +kernel)

def cell4660 : QuadraticCell :=
  ⟨48, ![1, 12, 30, 32, 43], ![18, 150, 366, 390, 522], 6544985/10^8, 193120049/10^8⟩
theorem cell4660_ok : cell4660.linearCheck = true ∨ cell4660.check = true :=
  Or.inl (by decide +kernel)

def cell4661 : QuadraticCell :=
  ⟨48, ![1, 12, 30, 33, 38], ![18, 150, 366, 402, 462], 6544985/10^8, 192044585/10^8⟩
theorem cell4661_ok : cell4661.linearCheck = true ∨ cell4661.check = true :=
  Or.inl (by decide +kernel)

def cell4662 : QuadraticCell :=
  ⟨48, ![1, 12, 30, 33, 39], ![18, 150, 366, 402, 474], 6544985/10^8, 196554387/10^8⟩
theorem cell4662_ok : cell4662.linearCheck = true ∨ cell4662.check = true :=
  Or.inl (by decide +kernel)

def cell4663 : QuadraticCell :=
  ⟨48, ![1, 12, 30, 33, 40], ![18, 150, 366, 402, 486], 6544985/10^8, 200223459/10^8⟩
theorem cell4663_ok : cell4663.linearCheck = true ∨ cell4663.check = true :=
  Or.inl (by decide +kernel)

def cell4664 : QuadraticCell :=
  ⟨48, ![1, 12, 30, 33, 41], ![18, 150, 366, 402, 498], 6544985/10^8, 203036037/10^8⟩
theorem cell4664_ok : cell4664.linearCheck = true ∨ cell4664.check = true :=
  Or.inl (by decide +kernel)

def cell4665 : QuadraticCell :=
  ⟨48, ![1, 12, 30, 33, 42], ![18, 150, 366, 402, 510], 6544985/10^8, 204980040/10^8⟩
theorem cell4665_ok : cell4665.linearCheck = true ∨ cell4665.check = true :=
  Or.inl (by decide +kernel)

def cell4666 : QuadraticCell :=
  ⟨48, ![1, 12, 30, 33, 43], ![18, 150, 366, 402, 522], 6544985/10^8, 206047118/10^8⟩
theorem cell4666_ok : cell4666.linearCheck = true ∨ cell4666.check = true :=
  Or.inl (by decide +kernel)

def cell4667 : QuadraticCell :=
  ⟨48, ![1, 12, 30, 34, 40], ![18, 150, 366, 414, 486], 6544985/10^8, 211970862/10^8⟩
theorem cell4667_ok : cell4667.linearCheck = true ∨ cell4667.check = true :=
  Or.inl (by decide +kernel)

def cell4668 : QuadraticCell :=
  ⟨48, ![1, 12, 30, 34, 41], ![18, 150, 366, 414, 498], 6544985/10^8, 215114312/10^8⟩
theorem cell4668_ok : cell4668.linearCheck = true ∨ cell4668.check = true :=
  Or.inr (by decide +kernel)

def cell4669 : QuadraticCell :=
  ⟨48, ![1, 12, 31, 32, 38], ![18, 150, 378, 390, 462], 6544985/10^8, 193191894/10^8⟩
theorem cell4669_ok : cell4669.linearCheck = true ∨ cell4669.check = true :=
  Or.inl (by decide +kernel)

def cell4670 : QuadraticCell :=
  ⟨48, ![1, 12, 31, 32, 39], ![18, 150, 378, 390, 474], 6544985/10^8, 197496176/10^8⟩
theorem cell4670_ok : cell4670.linearCheck = true ∨ cell4670.check = true :=
  Or.inl (by decide +kernel)

def cell4671 : QuadraticCell :=
  ⟨48, ![1, 12, 31, 32, 40], ![18, 150, 378, 390, 486], 6544985/10^8, 200955668/10^8⟩
theorem cell4671_ok : cell4671.linearCheck = true ∨ cell4671.check = true :=
  Or.inl (by decide +kernel)

def cell4672 : QuadraticCell :=
  ⟨48, ![1, 12, 31, 32, 41], ![18, 150, 378, 390, 498], 6544985/10^8, 203555511/10^8⟩
theorem cell4672_ok : cell4672.linearCheck = true ∨ cell4672.check = true :=
  Or.inl (by decide +kernel)

def cell4673 : QuadraticCell :=
  ⟨48, ![1, 12, 31, 32, 42], ![18, 150, 378, 390, 510], 6544985/10^8, 205284536/10^8⟩
theorem cell4673_ok : cell4673.linearCheck = true ∨ cell4673.check = true :=
  Or.inl (by decide +kernel)

def cell4674 : QuadraticCell :=
  ⟨48, ![1, 12, 31, 32, 43], ![18, 150, 378, 390, 522], 6544985/10^8, 206135319/10^8⟩
theorem cell4674_ok : cell4674.linearCheck = true ∨ cell4674.check = true :=
  Or.inl (by decide +kernel)

def cell4675 : QuadraticCell :=
  ⟨48, ![1, 12, 31, 33, 38], ![18, 150, 378, 402, 462], 6544985/10^8, 204872616/10^8⟩
theorem cell4675_ok : cell4675.linearCheck = true ∨ cell4675.check = true :=
  Or.inl (by decide +kernel)

def cell4676 : QuadraticCell :=
  ⟨48, ![1, 12, 31, 33, 39], ![18, 150, 378, 402, 474], 6544985/10^8, 209514668/10^8⟩
theorem cell4676_ok : cell4676.linearCheck = true ∨ cell4676.check = true :=
  Or.inl (by decide +kernel)

def cell4677 : QuadraticCell :=
  ⟨48, ![1, 12, 31, 33, 40], ![18, 150, 378, 402, 486], 6544985/10^8, 213267810/10^8⟩
theorem cell4677_ok : cell4677.linearCheck = true ∨ cell4677.check = true :=
  Or.inr (by decide +kernel)

def cell4678 : QuadraticCell :=
  ⟨48, ![1, 12, 31, 33, 41], ![18, 150, 378, 402, 498], 6544985/10^8, 216115541/10^8⟩
theorem cell4678_ok : cell4678.linearCheck = true ∨ cell4678.check = true :=
  Or.inr (by decide +kernel)

def cell4679 : QuadraticCell :=
  ⟨48, ![1, 12, 31, 33, 42], ![18, 150, 378, 402, 510], 6544985/10^8, 218045358/10^8⟩
theorem cell4679_ok : cell4679.linearCheck = true ∨ cell4679.check = true :=
  Or.inr (by decide +kernel)

def cell4680 : QuadraticCell :=
  ⟨48, ![1, 12, 31, 33, 43], ![18, 150, 378, 402, 522], 6544985/10^8, 219048800/10^8⟩
theorem cell4680_ok : cell4680.linearCheck = true ∨ cell4680.check = true :=
  Or.inr (by decide +kernel)

def cell4681 : QuadraticCell :=
  ⟨48, ![1, 12, 32, 32, 38], ![18, 150, 390, 390, 462], 6544985/10^8, 205524242/10^8⟩
theorem cell4681_ok : cell4681.linearCheck = true ∨ cell4681.check = true :=
  Or.inl (by decide +kernel)

def cell4682 : QuadraticCell :=
  ⟨48, ![1, 12, 32, 32, 39], ![18, 150, 390, 390, 474], 6544985/10^8, 210071815/10^8⟩
theorem cell4682_ok : cell4682.linearCheck = true ∨ cell4682.check = true :=
  Or.inl (by decide +kernel)

def cell4683 : QuadraticCell :=
  ⟨48, ![1, 12, 32, 32, 40], ![18, 150, 390, 390, 486], 6544985/10^8, 213728125/10^8⟩
theorem cell4683_ok : cell4683.linearCheck = true ∨ cell4683.check = true :=
  Or.inr (by decide +kernel)

def cell4684 : QuadraticCell :=
  ⟨48, ![1, 12, 32, 32, 41], ![18, 150, 390, 390, 498], 6544985/10^8, 216477096/10^8⟩
theorem cell4684_ok : cell4684.linearCheck = true ∨ cell4684.check = true :=
  Or.inr (by decide +kernel)

def cell4685 : QuadraticCell :=
  ⟨48, ![1, 12, 32, 32, 42], ![18, 150, 390, 390, 510], 6544985/10^8, 218306659/10^8⟩
theorem cell4685_ok : cell4685.linearCheck = true ∨ cell4685.check = true :=
  Or.inr (by decide +kernel)

def cell4686 : QuadraticCell :=
  ⟨48, ![1, 12, 32, 32, 43], ![18, 150, 390, 390, 522], 6544985/10^8, 219208789/10^8⟩
theorem cell4686_ok : cell4686.linearCheck = true ∨ cell4686.check = true :=
  Or.inr (by decide +kernel)

def cell4687 : QuadraticCell :=
  ⟨48, ![1, 12, 32, 32, 44], ![18, 150, 390, 390, 534], 6544985/10^8, 219179533/10^8⟩
theorem cell4687_ok : cell4687.linearCheck = true ∨ cell4687.check = true :=
  Or.inr (by decide +kernel)

def cell4688 : QuadraticCell :=
  ⟨48, ![1, 12, 32, 32, 45], ![18, 150, 390, 390, 546], 6544985/10^8, 218219020/10^8⟩
theorem cell4688_ok : cell4688.linearCheck = true ∨ cell4688.check = true :=
  Or.inr (by decide +kernel)

def cell4689 : QuadraticCell :=
  ⟨48, ![1, 12, 32, 33, 38], ![18, 150, 390, 402, 462], 6544985/10^8, 217322739/10^8⟩
theorem cell4689_ok : cell4689.linearCheck = true ∨ cell4689.check = true :=
  Or.inr (by decide +kernel)

def cell4690 : QuadraticCell :=
  ⟨48, ![1, 13, 13, 14, 24], ![18, 162, 162, 174, 294], 6544985/10^8, 305027748/10^8⟩
theorem cell4690_ok : cell4690.linearCheck = true ∨ cell4690.check = true :=
  Or.inl (by decide +kernel)

def cell4691 : QuadraticCell :=
  ⟨48, ![1, 13, 13, 14, 25], ![18, 162, 162, 174, 306], 6544985/10^8, 292276226/10^8⟩
theorem cell4691_ok : cell4691.linearCheck = true ∨ cell4691.check = true :=
  Or.inl (by decide +kernel)

def cell4692 : QuadraticCell :=
  ⟨48, ![1, 13, 13, 15, 24], ![18, 162, 162, 186, 294], 6544985/10^8, 299191597/10^8⟩
theorem cell4692_ok : cell4692.linearCheck = true ∨ cell4692.check = true :=
  Or.inl (by decide +kernel)

def cell4693 : QuadraticCell :=
  ⟨48, ![1, 13, 13, 15, 25], ![18, 162, 162, 186, 306], 6544985/10^8, 286334850/10^8⟩
theorem cell4693_ok : cell4693.linearCheck = true ∨ cell4693.check = true :=
  Or.inl (by decide +kernel)

def cell4694 : QuadraticCell :=
  ⟨48, ![1, 13, 14, 14, 24], ![18, 162, 174, 174, 294], 6544985/10^8, 300782774/10^8⟩
theorem cell4694_ok : cell4694.linearCheck = true ∨ cell4694.check = true :=
  Or.inl (by decide +kernel)

def cell4695 : QuadraticCell :=
  ⟨48, ![1, 13, 14, 14, 25], ![18, 162, 174, 174, 306], 6544985/10^8, 287920839/10^8⟩
theorem cell4695_ok : cell4695.linearCheck = true ∨ cell4695.check = true :=
  Or.inl (by decide +kernel)

def cell4696 : QuadraticCell :=
  ⟨48, ![1, 13, 14, 14, 26], ![18, 162, 174, 174, 318], 6544985/10^8, 275526847/10^8⟩
theorem cell4696_ok : cell4696.linearCheck = true ∨ cell4696.check = true :=
  Or.inr (by decide +kernel)

def cell4697 : QuadraticCell :=
  ⟨48, ![1, 13, 14, 15, 24], ![18, 162, 174, 186, 294], 6544985/10^8, 295437371/10^8⟩
theorem cell4697_ok : cell4697.linearCheck = true ∨ cell4697.check = true :=
  Or.inl (by decide +kernel)

def cell4698 : QuadraticCell :=
  ⟨48, ![1, 13, 14, 15, 25], ![18, 162, 174, 186, 306], 6544985/10^8, 282488835/10^8⟩
theorem cell4698_ok : cell4698.linearCheck = true ∨ cell4698.check = true :=
  Or.inl (by decide +kernel)

def cell4699 : QuadraticCell :=
  ⟨48, ![1, 13, 14, 15, 26], ![18, 162, 174, 186, 318], 6544985/10^8, 269928217/10^8⟩
theorem cell4699_ok : cell4699.linearCheck = true ∨ cell4699.check = true :=
  Or.inr (by decide +kernel)

def cell4700 : QuadraticCell :=
  ⟨48, ![1, 13, 14, 16, 22], ![18, 162, 174, 198, 270], 6544985/10^8, 315019087/10^8⟩
theorem cell4700_ok : cell4700.linearCheck = true ∨ cell4700.check = true :=
  Or.inl (by decide +kernel)

def cell4701 : QuadraticCell :=
  ⟨48, ![1, 13, 14, 16, 23], ![18, 162, 174, 198, 282], 6544985/10^8, 302099487/10^8⟩
theorem cell4701_ok : cell4701.linearCheck = true ∨ cell4701.check = true :=
  Or.inl (by decide +kernel)

def cell4702 : QuadraticCell :=
  ⟨48, ![1, 13, 14, 16, 24], ![18, 162, 174, 198, 294], 6544985/10^8, 289024819/10^8⟩
theorem cell4702_ok : cell4702.linearCheck = true ∨ cell4702.check = true :=
  Or.inl (by decide +kernel)

def cell4703 : QuadraticCell :=
  ⟨48, ![1, 13, 14, 16, 25], ![18, 162, 174, 198, 306], 6544985/10^8, 276012688/10^8⟩
theorem cell4703_ok : cell4703.linearCheck = true ∨ cell4703.check = true :=
  Or.inr (by decide +kernel)

def cell4704 : QuadraticCell :=
  ⟨48, ![1, 13, 14, 17, 22], ![18, 162, 174, 210, 270], 6544985/10^8, 307476999/10^8⟩
theorem cell4704_ok : cell4704.linearCheck = true ∨ cell4704.check = true :=
  Or.inl (by decide +kernel)

def cell4705 : QuadraticCell :=
  ⟨48, ![1, 13, 14, 17, 23], ![18, 162, 174, 210, 282], 6544985/10^8, 294637330/10^8⟩
theorem cell4705_ok : cell4705.linearCheck = true ∨ cell4705.check = true :=
  Or.inl (by decide +kernel)

def cell4706 : QuadraticCell :=
  ⟨48, ![1, 13, 14, 17, 24], ![18, 162, 174, 210, 294], 6544985/10^8, 281586086/10^8⟩
theorem cell4706_ok : cell4706.linearCheck = true ∨ cell4706.check = true :=
  Or.inl (by decide +kernel)

def cell4707 : QuadraticCell :=
  ⟨48, ![1, 13, 14, 18, 22], ![18, 162, 174, 222, 270], 6544985/10^8, 298931287/10^8⟩
theorem cell4707_ok : cell4707.linearCheck = true ∨ cell4707.check = true :=
  Or.inl (by decide +kernel)

def cell4708 : QuadraticCell :=
  ⟨48, ![1, 13, 14, 18, 23], ![18, 162, 174, 222, 282], 6544985/10^8, 286182556/10^8⟩
theorem cell4708_ok : cell4708.linearCheck = true ∨ cell4708.check = true :=
  Or.inl (by decide +kernel)

def cell4709 : QuadraticCell :=
  ⟨48, ![1, 13, 14, 19, 22], ![18, 162, 174, 234, 270], 6544985/10^8, 289446231/10^8⟩
theorem cell4709_ok : cell4709.linearCheck = true ∨ cell4709.check = true :=
  Or.inl (by decide +kernel)

def cell4710 : QuadraticCell :=
  ⟨48, ![1, 13, 14, 19, 23], ![18, 162, 174, 234, 282], 6544985/10^8, 276795991/10^8⟩
theorem cell4710_ok : cell4710.linearCheck = true ∨ cell4710.check = true :=
  Or.inr (by decide +kernel)

def cell4711 : QuadraticCell :=
  ⟨48, ![1, 13, 14, 20, 20], ![18, 162, 174, 246, 246], 6544985/10^8, 302537880/10^8⟩
theorem cell4711_ok : cell4711.linearCheck = true ∨ cell4711.check = true :=
  Or.inl (by decide +kernel)

def cell4712 : QuadraticCell :=
  ⟨48, ![1, 13, 14, 20, 21], ![18, 162, 174, 246, 258], 6544985/10^8, 291138011/10^8⟩
theorem cell4712_ok : cell4712.linearCheck = true ∨ cell4712.check = true :=
  Or.inl (by decide +kernel)

def cell4713 : QuadraticCell :=
  ⟨48, ![1, 13, 14, 21, 21], ![18, 162, 174, 258, 258], 6544985/10^8, 279885190/10^8⟩
theorem cell4713_ok : cell4713.linearCheck = true ∨ cell4713.check = true :=
  Or.inl (by decide +kernel)

def cell4714 : QuadraticCell :=
  ⟨48, ![1, 13, 14, 40, 42], ![18, 162, 174, 486, 510], 6544985/10^8, 284280523/10^8⟩
theorem cell4714_ok : cell4714.linearCheck = true ∨ cell4714.check = true :=
  Or.inl (by decide +kernel)

def cell4715 : QuadraticCell :=
  ⟨48, ![1, 13, 14, 40, 43], ![18, 162, 174, 486, 522], 6544985/10^8, 294469634/10^8⟩
theorem cell4715_ok : cell4715.linearCheck = true ∨ cell4715.check = true :=
  Or.inl (by decide +kernel)

def cell4716 : QuadraticCell :=
  ⟨48, ![1, 13, 14, 41, 41], ![18, 162, 174, 498, 498], 6544985/10^8, 285098437/10^8⟩
theorem cell4716_ok : cell4716.linearCheck = true ∨ cell4716.check = true :=
  Or.inl (by decide +kernel)

def cell4717 : QuadraticCell :=
  ⟨48, ![1, 13, 14, 41, 42], ![18, 162, 174, 498, 510], 6544985/10^8, 296218920/10^8⟩
theorem cell4717_ok : cell4717.linearCheck = true ∨ cell4717.check = true :=
  Or.inl (by decide +kernel)

def cell4718 : QuadraticCell :=
  ⟨48, ![1, 13, 14, 41, 43], ![18, 162, 174, 498, 522], 6544985/10^8, 306550392/10^8⟩
theorem cell4718_ok : cell4718.linearCheck = true ∨ cell4718.check = true :=
  Or.inl (by decide +kernel)

def cell4719 : QuadraticCell :=
  ⟨48, ![1, 13, 15, 15, 24], ![18, 162, 186, 186, 294], 6544985/10^8, 290582877/10^8⟩
theorem cell4719_ok : cell4719.linearCheck = true ∨ cell4719.check = true :=
  Or.inl (by decide +kernel)

def cell4720 : QuadraticCell :=
  ⟨48, ![1, 13, 15, 15, 25], ![18, 162, 186, 186, 306], 6544985/10^8, 277567432/10^8⟩
theorem cell4720_ok : cell4720.linearCheck = true ∨ cell4720.check = true :=
  Or.inr (by decide +kernel)

def cell4721 : QuadraticCell :=
  ⟨48, ![1, 13, 15, 16, 22], ![18, 162, 186, 198, 270], 6544985/10^8, 310530855/10^8⟩
theorem cell4721_ok : cell4721.linearCheck = true ∨ cell4721.check = true :=
  Or.inl (by decide +kernel)

def cell4722 : QuadraticCell :=
  ⟨48, ![1, 13, 15, 16, 23], ![18, 162, 186, 198, 282], 6544985/10^8, 297703863/10^8⟩
theorem cell4722_ok : cell4722.linearCheck = true ∨ cell4722.check = true :=
  Or.inl (by decide +kernel)

def cell4723 : QuadraticCell :=
  ⟨48, ![1, 13, 15, 16, 24], ![18, 162, 186, 198, 294], 6544985/10^8, 284657324/10^8⟩
theorem cell4723_ok : cell4723.linearCheck = true ∨ cell4723.check = true :=
  Or.inl (by decide +kernel)

def cell4724 : QuadraticCell :=
  ⟨48, ![1, 13, 15, 16, 25], ![18, 162, 186, 198, 306], 6544985/10^8, 271599005/10^8⟩
theorem cell4724_ok : cell4724.linearCheck = true ∨ cell4724.check = true :=
  Or.inr (by decide +kernel)

def cell4725 : QuadraticCell :=
  ⟨48, ![1, 13, 15, 17, 22], ![18, 162, 186, 210, 270], 6544985/10^8, 303422209/10^8⟩
theorem cell4725_ok : cell4725.linearCheck = true ∨ cell4725.check = true :=
  Or.inl (by decide +kernel)

def cell4726 : QuadraticCell :=
  ⟨48, ![1, 13, 15, 17, 23], ![18, 162, 186, 210, 282], 6544985/10^8, 290697766/10^8⟩
theorem cell4726_ok : cell4726.linearCheck = true ∨ cell4726.check = true :=
  Or.inl (by decide +kernel)

def cell4727 : QuadraticCell :=
  ⟨48, ![1, 13, 15, 17, 24], ![18, 162, 186, 210, 294], 6544985/10^8, 277697164/10^8⟩
theorem cell4727_ok : cell4727.linearCheck = true ∨ cell4727.check = true :=
  Or.inl (by decide +kernel)

def cell4728 : QuadraticCell :=
  ⟨48, ![1, 13, 15, 18, 22], ![18, 162, 186, 222, 270], 6544985/10^8, 295294773/10^8⟩
theorem cell4728_ok : cell4728.linearCheck = true ∨ cell4728.check = true :=
  Or.inl (by decide +kernel)

def cell4729 : QuadraticCell :=
  ⟨48, ![1, 13, 15, 18, 23], ![18, 162, 186, 222, 282], 6544985/10^8, 282684713/10^8⟩
theorem cell4729_ok : cell4729.linearCheck = true ∨ cell4729.check = true :=
  Or.inl (by decide +kernel)

def cell4730 : QuadraticCell :=
  ⟨48, ![1, 13, 15, 19, 22], ![18, 162, 186, 234, 270], 6544985/10^8, 286207212/10^8⟩
theorem cell4730_ok : cell4730.linearCheck = true ∨ cell4730.check = true :=
  Or.inl (by decide +kernel)

def cell4731 : QuadraticCell :=
  ⟨48, ![1, 13, 15, 19, 23], ![18, 162, 186, 234, 282], 6544985/10^8, 273719876/10^8⟩
theorem cell4731_ok : cell4731.linearCheck = true ∨ cell4731.check = true :=
  Or.inr (by decide +kernel)

def cell4732 : QuadraticCell :=
  ⟨48, ![1, 13, 15, 20, 20], ![18, 162, 186, 246, 246], 6544985/10^8, 299141787/10^8⟩
theorem cell4732_ok : cell4732.linearCheck = true ∨ cell4732.check = true :=
  Or.inl (by decide +kernel)

def cell4733 : QuadraticCell :=
  ⟨48, ![1, 13, 15, 20, 21], ![18, 162, 186, 246, 258], 6544985/10^8, 288027702/10^8⟩
theorem cell4733_ok : cell4733.linearCheck = true ∨ cell4733.check = true :=
  Or.inl (by decide +kernel)

def cell4734 : QuadraticCell :=
  ⟨48, ![1, 13, 15, 21, 21], ![18, 162, 186, 258, 258], 6544985/10^8, 277085387/10^8⟩
theorem cell4734_ok : cell4734.linearCheck = true ∨ cell4734.check = true :=
  Or.inr (by decide +kernel)

def cell4735 : QuadraticCell :=
  ⟨48, ![1, 13, 15, 40, 43], ![18, 162, 186, 486, 522], 6544985/10^8, 281523216/10^8⟩
theorem cell4735_ok : cell4735.linearCheck = true ∨ cell4735.check = true :=
  Or.inl (by decide +kernel)

def cell4736 : QuadraticCell :=
  ⟨48, ![1, 13, 15, 41, 42], ![18, 162, 186, 498, 510], 6544985/10^8, 283292107/10^8⟩
theorem cell4736_ok : cell4736.linearCheck = true ∨ cell4736.check = true :=
  Or.inl (by decide +kernel)

def cell4737 : QuadraticCell :=
  ⟨48, ![1, 13, 15, 41, 43], ![18, 162, 186, 498, 522], 6544985/10^8, 293573762/10^8⟩
theorem cell4737_ok : cell4737.linearCheck = true ∨ cell4737.check = true :=
  Or.inl (by decide +kernel)

def cell4738 : QuadraticCell :=
  ⟨48, ![1, 13, 16, 16, 22], ![18, 162, 198, 198, 270], 6544985/10^8, 304932086/10^8⟩
theorem cell4738_ok : cell4738.linearCheck = true ∨ cell4738.check = true :=
  Or.inl (by decide +kernel)

def cell4739 : QuadraticCell :=
  ⟨48, ![1, 13, 16, 16, 23], ![18, 162, 198, 198, 282], 6544985/10^8, 292215805/10^8⟩
theorem cell4739_ok : cell4739.linearCheck = true ∨ cell4739.check = true :=
  Or.inl (by decide +kernel)

def cell4740 : QuadraticCell :=
  ⟨48, ![1, 13, 16, 16, 24], ![18, 162, 198, 198, 294], 6544985/10^8, 279219236/10^8⟩
theorem cell4740_ok : cell4740.linearCheck = true ∨ cell4740.check = true :=
  Or.inl (by decide +kernel)

def cell4741 : QuadraticCell :=
  ⟨48, ![1, 13, 16, 16, 29], ![18, 162, 198, 198, 354], 6544985/10^8, 218083887/10^8⟩
theorem cell4741_ok : cell4741.linearCheck = true ∨ cell4741.check = true :=
  Or.inr (by decide +kernel)

def cell4742 : QuadraticCell :=
  ⟨48, ![1, 13, 16, 17, 22], ![18, 162, 198, 210, 270], 6544985/10^8, 298259083/10^8⟩
theorem cell4742_ok : cell4742.linearCheck = true ∨ cell4742.check = true :=
  Or.inl (by decide +kernel)

def cell4743 : QuadraticCell :=
  ⟨48, ![1, 13, 16, 17, 23], ![18, 162, 198, 210, 282], 6544985/10^8, 285669312/10^8⟩
theorem cell4743_ok : cell4743.linearCheck = true ∨ cell4743.check = true :=
  Or.inl (by decide +kernel)

def cell4744 : QuadraticCell :=
  ⟨48, ![1, 13, 16, 17, 24], ![18, 162, 198, 210, 294], 6544985/10^8, 272742704/10^8⟩
theorem cell4744_ok : cell4744.linearCheck = true ∨ cell4744.check = true :=
  Or.inr (by decide +kernel)

def cell4745 : QuadraticCell :=
  ⟨48, ![1, 13, 16, 17, 28], ![18, 162, 198, 210, 342], 6544985/10^8, 221898125/10^8⟩
theorem cell4745_ok : cell4745.linearCheck = true ∨ cell4745.check = true :=
  Or.inr (by decide +kernel)

def cell4746 : QuadraticCell :=
  ⟨48, ![1, 13, 16, 17, 29], ![18, 162, 198, 210, 354], 6544985/10^8, 210763083/10^8⟩
theorem cell4746_ok : cell4746.linearCheck = true ∨ cell4746.check = true :=
  Or.inl (by decide +kernel)

def cell4747 : QuadraticCell :=
  ⟨48, ![1, 13, 16, 19, 27], ![18, 162, 198, 234, 330], 6544985/10^8, 217836605/10^8⟩
theorem cell4747_ok : cell4747.linearCheck = true ∨ cell4747.check = true :=
  Or.inr (by decide +kernel)

def cell4748 : QuadraticCell :=
  ⟨48, ![1, 13, 16, 20, 26], ![18, 162, 198, 246, 318], 6544985/10^8, 221490686/10^8⟩
theorem cell4748_ok : cell4748.linearCheck = true ∨ cell4748.check = true :=
  Or.inr (by decide +kernel)

def cell4749 : QuadraticCell :=
  ⟨48, ![1, 13, 16, 20, 27], ![18, 162, 198, 246, 330], 6544985/10^8, 208497078/10^8⟩
theorem cell4749_ok : cell4749.linearCheck = true ∨ cell4749.check = true :=
  Or.inl (by decide +kernel)

def cell4750 : QuadraticCell :=
  ⟨48, ![1, 13, 16, 21, 26], ![18, 162, 198, 258, 318], 6544985/10^8, 211423264/10^8⟩
theorem cell4750_ok : cell4750.linearCheck = true ∨ cell4750.check = true :=
  Or.inl (by decide +kernel)

def cell4751 : QuadraticCell :=
  ⟨48, ![1, 13, 16, 21, 27], ![18, 162, 198, 258, 330], 6544985/10^8, 198380140/10^8⟩
theorem cell4751_ok : cell4751.linearCheck = true ∨ cell4751.check = true :=
  Or.inl (by decide +kernel)

def cell4752 : QuadraticCell :=
  ⟨48, ![1, 13, 16, 41, 43], ![18, 162, 198, 498, 522], 6544985/10^8, 280952391/10^8⟩
theorem cell4752_ok : cell4752.linearCheck = true ∨ cell4752.check = true :=
  Or.inl (by decide +kernel)

def cell4753 : QuadraticCell :=
  ⟨48, ![1, 13, 17, 17, 22], ![18, 162, 210, 210, 270], 6544985/10^8, 292019844/10^8⟩
theorem cell4753_ok : cell4753.linearCheck = true ∨ cell4753.check = true :=
  Or.inl (by decide +kernel)

def cell4754 : QuadraticCell :=
  ⟨48, ![1, 13, 17, 17, 23], ![18, 162, 210, 210, 282], 6544985/10^8, 279581903/10^8⟩
theorem cell4754_ok : cell4754.linearCheck = true ∨ cell4754.check = true :=
  Or.inl (by decide +kernel)

def cell4755 : QuadraticCell :=
  ⟨48, ![1, 13, 17, 17, 28], ![18, 162, 210, 210, 342], 6544985/10^8, 215502852/10^8⟩
theorem cell4755_ok : cell4755.linearCheck = true ∨ cell4755.check = true :=
  Or.inr (by decide +kernel)

def cell4756 : QuadraticCell :=
  ⟨48, ![1, 13, 17, 17, 29], ![18, 162, 210, 210, 354], 6544985/10^8, 204019064/10^8⟩
theorem cell4756_ok : cell4756.linearCheck = true ∨ cell4756.check = true :=
  Or.inl (by decide +kernel)

def cell4757 : QuadraticCell :=
  ⟨48, ![1, 13, 17, 18, 27], ![18, 162, 210, 222, 330], 6544985/10^8, 220746751/10^8⟩
theorem cell4757_ok : cell4757.linearCheck = true ∨ cell4757.check = true :=
  Or.inr (by decide +kernel)

def cell4758 : QuadraticCell :=
  ⟨48, ![1, 13, 17, 19, 27], ![18, 162, 210, 234, 330], 6544985/10^8, 212792490/10^8⟩
theorem cell4758_ok : cell4758.linearCheck = true ∨ cell4758.check = true :=
  Or.inr (by decide +kernel)

def cell4759 : QuadraticCell :=
  ⟨48, ![1, 13, 17, 20, 26], ![18, 162, 210, 246, 318], 6544985/10^8, 217056604/10^8⟩
theorem cell4759_ok : cell4759.linearCheck = true ∨ cell4759.check = true :=
  Or.inr (by decide +kernel)

def cell4760 : QuadraticCell :=
  ⟨48, ![1, 13, 17, 20, 27], ![18, 162, 210, 246, 330], 6544985/10^8, 203997662/10^8⟩
theorem cell4760_ok : cell4760.linearCheck = true ∨ cell4760.check = true :=
  Or.inl (by decide +kernel)

def cell4761 : QuadraticCell :=
  ⟨48, ![1, 13, 17, 21, 26], ![18, 162, 210, 258, 318], 6544985/10^8, 207488796/10^8⟩
theorem cell4761_ok : cell4761.linearCheck = true ∨ cell4761.check = true :=
  Or.inl (by decide +kernel)

def cell4762 : QuadraticCell :=
  ⟨48, ![1, 13, 17, 21, 27], ![18, 162, 210, 258, 330], 6544985/10^8, 194409498/10^8⟩
theorem cell4762_ok : cell4762.linearCheck = true ∨ cell4762.check = true :=
  Or.inl (by decide +kernel)

def cell4763 : QuadraticCell :=
  ⟨48, ![1, 13, 18, 18, 27], ![18, 162, 222, 222, 330], 6544985/10^8, 214240446/10^8⟩
theorem cell4763_ok : cell4763.linearCheck = true ∨ cell4763.check = true :=
  Or.inr (by decide +kernel)

def cell4764 : QuadraticCell :=
  ⟨48, ![1, 13, 18, 19, 26], ![18, 162, 222, 234, 318], 6544985/10^8, 219921921/10^8⟩
theorem cell4764_ok : cell4764.linearCheck = true ∨ cell4764.check = true :=
  Or.inr (by decide +kernel)

def cell4765 : QuadraticCell :=
  ⟨48, ![1, 13, 18, 19, 27], ![18, 162, 222, 234, 330], 6544985/10^8, 206856865/10^8⟩
theorem cell4765_ok : cell4765.linearCheck = true ∨ cell4765.check = true :=
  Or.inl (by decide +kernel)

def cell4766 : QuadraticCell :=
  ⟨48, ![1, 13, 19, 19, 26], ![18, 162, 234, 234, 318], 6544985/10^8, 213137392/10^8⟩
theorem cell4766_ok : cell4766.linearCheck = true ∨ cell4766.check = true :=
  Or.inr (by decide +kernel)

def cell4767 : QuadraticCell :=
  ⟨48, ![1, 13, 19, 19, 27], ![18, 162, 234, 234, 330], 6544985/10^8, 200056897/10^8⟩
theorem cell4767_ok : cell4767.linearCheck = true ∨ cell4767.check = true :=
  Or.inl (by decide +kernel)

def cell4768 : QuadraticCell :=
  ⟨48, ![1, 13, 30, 32, 38], ![18, 162, 366, 390, 462], 6544985/10^8, 173976110/10^8⟩
theorem cell4768_ok : cell4768.linearCheck = true ∨ cell4768.check = true :=
  Or.inl (by decide +kernel)

def cell4769 : QuadraticCell :=
  ⟨48, ![1, 13, 30, 32, 39], ![18, 162, 366, 390, 474], 6544985/10^8, 177334910/10^8⟩
theorem cell4769_ok : cell4769.linearCheck = true ∨ cell4769.check = true :=
  Or.inl (by decide +kernel)

def cell4770 : QuadraticCell :=
  ⟨48, ![1, 13, 30, 32, 40], ![18, 162, 366, 390, 486], 6544985/10^8, 179941653/10^8⟩
theorem cell4770_ok : cell4770.linearCheck = true ∨ cell4770.check = true :=
  Or.inl (by decide +kernel)

def cell4771 : QuadraticCell :=
  ⟨48, ![1, 13, 30, 32, 41], ![18, 162, 366, 390, 498], 6544985/10^8, 181784862/10^8⟩
theorem cell4771_ok : cell4771.linearCheck = true ∨ cell4771.check = true :=
  Or.inl (by decide +kernel)

def cell4772 : QuadraticCell :=
  ⟨48, ![1, 13, 30, 32, 42], ![18, 162, 366, 390, 510], 6544985/10^8, 182856430/10^8⟩
theorem cell4772_ok : cell4772.linearCheck = true ∨ cell4772.check = true :=
  Or.inl (by decide +kernel)

def cell4773 : QuadraticCell :=
  ⟨48, ![1, 13, 30, 32, 43], ![18, 162, 366, 390, 522], 6544985/10^8, 183151651/10^8⟩
theorem cell4773_ok : cell4773.linearCheck = true ∨ cell4773.check = true :=
  Or.inl (by decide +kernel)

def cell4774 : QuadraticCell :=
  ⟨48, ![1, 13, 30, 33, 38], ![18, 162, 366, 402, 462], 6544985/10^8, 185176845/10^8⟩
theorem cell4774_ok : cell4774.linearCheck = true ∨ cell4774.check = true :=
  Or.inl (by decide +kernel)

def cell4775 : QuadraticCell :=
  ⟨48, ![1, 13, 30, 33, 39], ![18, 162, 366, 402, 474], 6544985/10^8, 188977309/10^8⟩
theorem cell4775_ok : cell4775.linearCheck = true ∨ cell4775.check = true :=
  Or.inl (by decide +kernel)

def cell4776 : QuadraticCell :=
  ⟨48, ![1, 13, 30, 33, 40], ![18, 162, 366, 402, 486], 6544985/10^8, 191968937/10^8⟩
theorem cell4776_ok : cell4776.linearCheck = true ∨ cell4776.check = true :=
  Or.inl (by decide +kernel)

def cell4777 : QuadraticCell :=
  ⟨48, ![1, 13, 30, 33, 41], ![18, 162, 366, 402, 498], 6544985/10^8, 194138902/10^8⟩
theorem cell4777_ok : cell4777.linearCheck = true ∨ cell4777.check = true :=
  Or.inl (by decide +kernel)

def cell4778 : QuadraticCell :=
  ⟨48, ![1, 13, 30, 33, 42], ![18, 162, 366, 402, 510], 6544985/10^8, 195477895/10^8⟩
theorem cell4778_ok : cell4778.linearCheck = true ∨ cell4778.check = true :=
  Or.inl (by decide +kernel)

def cell4779 : QuadraticCell :=
  ⟨48, ![1, 13, 30, 33, 43], ![18, 162, 366, 402, 522], 6544985/10^8, 195980177/10^8⟩
theorem cell4779_ok : cell4779.linearCheck = true ∨ cell4779.check = true :=
  Or.inl (by decide +kernel)

def cell4780 : QuadraticCell :=
  ⟨48, ![1, 13, 30, 34, 40], ![18, 162, 366, 414, 486], 6544985/10^8, 203416148/10^8⟩
theorem cell4780_ok : cell4780.linearCheck = true ∨ cell4780.check = true :=
  Or.inl (by decide +kernel)

def cell4781 : QuadraticCell :=
  ⟨48, ![1, 13, 30, 34, 41], ![18, 162, 366, 414, 498], 6544985/10^8, 205971578/10^8⟩
theorem cell4781_ok : cell4781.linearCheck = true ∨ cell4781.check = true :=
  Or.inl (by decide +kernel)

def cell4782 : QuadraticCell :=
  ⟨48, ![1, 13, 30, 35, 40], ![18, 162, 366, 426, 486], 6544985/10^8, 214195529/10^8⟩
theorem cell4782_ok : cell4782.linearCheck = true ∨ cell4782.check = true :=
  Or.inr (by decide +kernel)

def cell4783 : QuadraticCell :=
  ⟨48, ![1, 13, 30, 35, 41], ![18, 162, 366, 426, 498], 6544985/10^8, 217181634/10^8⟩
theorem cell4783_ok : cell4783.linearCheck = true ∨ cell4783.check = true :=
  Or.inr (by decide +kernel)

def cell4784 : QuadraticCell :=
  ⟨48, ![1, 13, 31, 32, 38], ![18, 162, 378, 390, 462], 6544985/10^8, 186512283/10^8⟩
theorem cell4784_ok : cell4784.linearCheck = true ∨ cell4784.check = true :=
  Or.inl (by decide +kernel)

def cell4785 : QuadraticCell :=
  ⟨48, ![1, 13, 31, 32, 39], ![18, 162, 378, 390, 474], 6544985/10^8, 190099759/10^8⟩
theorem cell4785_ok : cell4785.linearCheck = true ∨ cell4785.check = true :=
  Or.inl (by decide +kernel)

def cell4786 : QuadraticCell :=
  ⟨48, ![1, 13, 31, 32, 40], ![18, 162, 378, 390, 486], 6544985/10^8, 192873541/10^8⟩
theorem cell4786_ok : cell4786.linearCheck = true ∨ cell4786.check = true :=
  Or.inl (by decide +kernel)

def cell4787 : QuadraticCell :=
  ⟨48, ![1, 13, 31, 32, 41], ![18, 162, 378, 390, 498], 6544985/10^8, 194821738/10^8⟩
theorem cell4787_ok : cell4787.linearCheck = true ∨ cell4787.check = true :=
  Or.inl (by decide +kernel)

def cell4788 : QuadraticCell :=
  ⟨48, ![1, 13, 31, 32, 42], ![18, 162, 378, 390, 510], 6544985/10^8, 195935996/10^8⟩
theorem cell4788_ok : cell4788.linearCheck = true ∨ cell4788.check = true :=
  Or.inl (by decide +kernel)

def cell4789 : QuadraticCell :=
  ⟨48, ![1, 13, 31, 32, 43], ![18, 162, 378, 390, 522], 6544985/10^8, 196211538/10^8⟩
theorem cell4789_ok : cell4789.linearCheck = true ∨ cell4789.check = true :=
  Or.inl (by decide +kernel)

def cell4790 : QuadraticCell :=
  ⟨48, ![1, 13, 31, 33, 38], ![18, 162, 378, 402, 462], 6544985/10^8, 197838707/10^8⟩
theorem cell4790_ok : cell4790.linearCheck = true ∨ cell4790.check = true :=
  Or.inl (by decide +kernel)

def cell4791 : QuadraticCell :=
  ⟨48, ![1, 13, 31, 33, 39], ![18, 162, 378, 402, 474], 6544985/10^8, 201824717/10^8⟩
theorem cell4791_ok : cell4791.linearCheck = true ∨ cell4791.check = true :=
  Or.inl (by decide +kernel)

def cell4792 : QuadraticCell :=
  ⟨48, ![1, 13, 31, 33, 40], ![18, 162, 378, 402, 486], 6544985/10^8, 204948341/10^8⟩
theorem cell4792_ok : cell4792.linearCheck = true ∨ cell4792.check = true :=
  Or.inl (by decide +kernel)

def cell4793 : QuadraticCell :=
  ⟨48, ![1, 13, 31, 33, 41], ![18, 162, 378, 402, 498], 6544985/10^8, 207196120/10^8⟩
theorem cell4793_ok : cell4793.linearCheck = true ∨ cell4793.check = true :=
  Or.inl (by decide +kernel)

def cell4794 : QuadraticCell :=
  ⟨48, ![1, 13, 31, 33, 42], ![18, 162, 378, 402, 510], 6544985/10^8, 208558369/10^8⟩
theorem cell4794_ok : cell4794.linearCheck = true ∨ cell4794.check = true :=
  Or.inl (by decide +kernel)

def cell4795 : QuadraticCell :=
  ⟨48, ![1, 13, 31, 33, 43], ![18, 162, 378, 402, 522], 6544985/10^8, 209029222/10^8⟩
theorem cell4795_ok : cell4795.linearCheck = true ∨ cell4795.check = true :=
  Or.inl (by decide +kernel)

def cell4796 : QuadraticCell :=
  ⟨48, ![1, 13, 31, 34, 40], ![18, 162, 378, 414, 486], 6544985/10^8, 216439450/10^8⟩
theorem cell4796_ok : cell4796.linearCheck = true ∨ cell4796.check = true :=
  Or.inr (by decide +kernel)

def cell4797 : QuadraticCell :=
  ⟨48, ![1, 13, 31, 34, 41], ![18, 162, 378, 414, 498], 6544985/10^8, 219045124/10^8⟩
theorem cell4797_ok : cell4797.linearCheck = true ∨ cell4797.check = true :=
  Or.inr (by decide +kernel)

def cell4798 : QuadraticCell :=
  ⟨48, ![1, 13, 32, 32, 38], ![18, 162, 390, 390, 462], 6544985/10^8, 198576052/10^8⟩
theorem cell4798_ok : cell4798.linearCheck = true ∨ cell4798.check = true :=
  Or.inl (by decide +kernel)

def cell4799 : QuadraticCell :=
  ⟨48, ![1, 13, 32, 32, 39], ![18, 162, 390, 390, 474], 6544985/10^8, 202464457/10^8⟩
theorem cell4799_ok : cell4799.linearCheck = true ∨ cell4799.check = true :=
  Or.inl (by decide +kernel)

def cell4800 : QuadraticCell :=
  ⟨48, ![1, 13, 32, 32, 40], ![18, 162, 390, 390, 486], 6544985/10^8, 205487818/10^8⟩
theorem cell4800_ok : cell4800.linearCheck = true ∨ cell4800.check = true :=
  Or.inl (by decide +kernel)

def cell4801 : QuadraticCell :=
  ⟨48, ![1, 13, 32, 32, 41], ![18, 162, 390, 390, 498], 6544985/10^8, 207633106/10^8⟩
theorem cell4801_ok : cell4801.linearCheck = true ∨ cell4801.check = true :=
  Or.inl (by decide +kernel)

def cell4802 : QuadraticCell :=
  ⟨48, ![1, 13, 32, 32, 42], ![18, 162, 390, 390, 510], 6544985/10^8, 208891074/10^8⟩
theorem cell4802_ok : cell4802.linearCheck = true ∨ cell4802.check = true :=
  Or.inl (by decide +kernel)

def cell4803 : QuadraticCell :=
  ⟨48, ![1, 13, 32, 32, 43], ![18, 162, 390, 390, 522], 6544985/10^8, 209256304/10^8⟩
theorem cell4803_ok : cell4803.linearCheck = true ∨ cell4803.check = true :=
  Or.inl (by decide +kernel)

def cell4804 : QuadraticCell :=
  ⟨48, ![1, 13, 32, 32, 44], ![18, 162, 390, 390, 534], 6544985/10^8, 208727224/10^8⟩
theorem cell4804_ok : cell4804.linearCheck = true ∨ cell4804.check = true :=
  Or.inl (by decide +kernel)

def cell4805 : QuadraticCell :=
  ⟨48, ![1, 13, 32, 32, 45], ![18, 162, 390, 390, 546], 6544985/10^8, 207306112/10^8⟩
theorem cell4805_ok : cell4805.linearCheck = true ∨ cell4805.check = true :=
  Or.inl (by decide +kernel)

def cell4806 : QuadraticCell :=
  ⟨48, ![1, 13, 32, 33, 38], ![18, 162, 390, 402, 462], 6544985/10^8, 210059631/10^8⟩
theorem cell4806_ok : cell4806.linearCheck = true ∨ cell4806.check = true :=
  Or.inl (by decide +kernel)

def cell4807 : QuadraticCell :=
  ⟨48, ![1, 13, 32, 33, 39], ![18, 162, 390, 402, 474], 6544985/10^8, 214304532/10^8⟩
theorem cell4807_ok : cell4807.linearCheck = true ∨ cell4807.check = true :=
  Or.inr (by decide +kernel)

def cell4808 : QuadraticCell :=
  ⟨48, ![1, 13, 32, 33, 40], ![18, 162, 390, 402, 486], 6544985/10^8, 217642232/10^8⟩
theorem cell4808_ok : cell4808.linearCheck = true ∨ cell4808.check = true :=
  Or.inr (by decide +kernel)

def cell4809 : QuadraticCell :=
  ⟨48, ![1, 13, 32, 33, 41], ![18, 162, 390, 402, 498], 6544985/10^8, 220057963/10^8⟩
theorem cell4809_ok : cell4809.linearCheck = true ∨ cell4809.check = true :=
  Or.inr (by decide +kernel)

def cell4810 : QuadraticCell :=
  ⟨48, ![1, 14, 14, 18, 22], ![18, 174, 174, 222, 270], 6544985/10^8, 296973539/10^8⟩
theorem cell4810_ok : cell4810.linearCheck = true ∨ cell4810.check = true :=
  Or.inl (by decide +kernel)

def cell4811 : QuadraticCell :=
  ⟨48, ![1, 14, 14, 18, 23], ![18, 174, 174, 222, 282], 6544985/10^8, 284367334/10^8⟩
theorem cell4811_ok : cell4811.linearCheck = true ∨ cell4811.check = true :=
  Or.inl (by decide +kernel)

def cell4812 : QuadraticCell :=
  ⟨48, ![1, 14, 14, 18, 24], ![18, 174, 174, 222, 294], 6544985/10^8, 271431194/10^8⟩
theorem cell4812_ok : cell4812.linearCheck = true ∨ cell4812.check = true :=
  Or.inr (by decide +kernel)

def cell4813 : QuadraticCell :=
  ⟨48, ![1, 14, 14, 19, 22], ![18, 174, 174, 234, 270], 6544985/10^8, 287895779/10^8⟩
theorem cell4813_ok : cell4813.linearCheck = true ∨ cell4813.check = true :=
  Or.inl (by decide +kernel)

def cell4814 : QuadraticCell :=
  ⟨48, ![1, 14, 14, 19, 23], ![18, 174, 174, 234, 282], 6544985/10^8, 275412120/10^8⟩
theorem cell4814_ok : cell4814.linearCheck = true ∨ cell4814.check = true :=
  Or.inr (by decide +kernel)

def cell4815 : QuadraticCell :=
  ⟨48, ![1, 14, 14, 20, 20], ![18, 174, 174, 246, 246], 6544985/10^8, 300826493/10^8⟩
theorem cell4815_ok : cell4815.linearCheck = true ∨ cell4815.check = true :=
  Or.inl (by decide +kernel)

def cell4816 : QuadraticCell :=
  ⟨48, ![1, 14, 14, 20, 21], ![18, 174, 174, 246, 258], 6544985/10^8, 289718956/10^8⟩
theorem cell4816_ok : cell4816.linearCheck = true ∨ cell4816.check = true :=
  Or.inl (by decide +kernel)

def cell4817 : QuadraticCell :=
  ⟨48, ![1, 14, 14, 20, 22], ![18, 174, 174, 246, 270], 6544985/10^8, 277924539/10^8⟩
theorem cell4817_ok : cell4817.linearCheck = true ∨ cell4817.check = true :=
  Or.inl (by decide +kernel)

def cell4818 : QuadraticCell :=
  ⟨48, ![1, 14, 14, 21, 21], ![18, 174, 174, 258, 258], 6544985/10^8, 278782663/10^8⟩
theorem cell4818_ok : cell4818.linearCheck = true ∨ cell4818.check = true :=
  Or.inl (by decide +kernel)

def cell4819 : QuadraticCell :=
  ⟨48, ![1, 14, 14, 39, 44], ![18, 174, 174, 474, 534], 6544985/10^8, 278008555/10^8⟩
theorem cell4819_ok : cell4819.linearCheck = true ∨ cell4819.check = true :=
  Or.inl (by decide +kernel)

def cell4820 : QuadraticCell :=
  ⟨48, ![1, 14, 14, 39, 45], ![18, 174, 174, 474, 546], 6544985/10^8, 286272996/10^8⟩
theorem cell4820_ok : cell4820.linearCheck = true ∨ cell4820.check = true :=
  Or.inl (by decide +kernel)

def cell4821 : QuadraticCell :=
  ⟨48, ![1, 14, 14, 40, 43], ![18, 174, 174, 486, 522], 6544985/10^8, 281389595/10^8⟩
theorem cell4821_ok : cell4821.linearCheck = true ∨ cell4821.check = true :=
  Or.inl (by decide +kernel)

def cell4822 : QuadraticCell :=
  ⟨48, ![1, 14, 14, 40, 44], ![18, 174, 174, 486, 534], 6544985/10^8, 290698947/10^8⟩
theorem cell4822_ok : cell4822.linearCheck = true ∨ cell4822.check = true :=
  Or.inl (by decide +kernel)

def cell4823 : QuadraticCell :=
  ⟨48, ![1, 14, 14, 40, 45], ![18, 174, 174, 486, 546], 6544985/10^8, 299066614/10^8⟩
theorem cell4823_ok : cell4823.linearCheck = true ∨ cell4823.check = true :=
  Or.inl (by decide +kernel)

def cell4824 : QuadraticCell :=
  ⟨48, ![1, 14, 14, 41, 42], ![18, 174, 174, 498, 510], 6544985/10^8, 283140813/10^8⟩
theorem cell4824_ok : cell4824.linearCheck = true ∨ cell4824.check = true :=
  Or.inl (by decide +kernel)

def cell4825 : QuadraticCell :=
  ⟨48, ![1, 14, 14, 41, 43], ![18, 174, 174, 498, 522], 6544985/10^8, 293470143/10^8⟩
theorem cell4825_ok : cell4825.linearCheck = true ∨ cell4825.check = true :=
  Or.inl (by decide +kernel)

def cell4826 : QuadraticCell :=
  ⟨48, ![1, 14, 14, 41, 44], ![18, 174, 174, 498, 534], 6544985/10^8, 302930116/10^8⟩
theorem cell4826_ok : cell4826.linearCheck = true ∨ cell4826.check = true :=
  Or.inl (by decide +kernel)

def cell4827 : QuadraticCell :=
  ⟨48, ![1, 14, 14, 41, 45], ![18, 174, 174, 498, 546], 6544985/10^8, 311444980/10^8⟩
theorem cell4827_ok : cell4827.linearCheck = true ∨ cell4827.check = true :=
  Or.inl (by decide +kernel)

def cell4828 : QuadraticCell :=
  ⟨48, ![1, 14, 14, 42, 42], ![18, 174, 174, 510, 510], 6544985/10^8, 294413139/10^8⟩
theorem cell4828_ok : cell4828.linearCheck = true ∨ cell4828.check = true :=
  Or.inl (by decide +kernel)

def cell4829 : QuadraticCell :=
  ⟨48, ![1, 14, 14, 42, 43], ![18, 174, 174, 510, 522], 6544985/10^8, 304917004/10^8⟩
theorem cell4829_ok : cell4829.linearCheck = true ∨ cell4829.check = true :=
  Or.inl (by decide +kernel)

def cell4830 : QuadraticCell :=
  ⟨48, ![1, 14, 14, 43, 43], ![18, 174, 174, 522, 522], 6544985/10^8, 315613478/10^8⟩
theorem cell4830_ok : cell4830.linearCheck = true ∨ cell4830.check = true :=
  Or.inl (by decide +kernel)

def cell4831 : QuadraticCell :=
  ⟨48, ![1, 14, 15, 18, 22], ![18, 174, 186, 222, 270], 6544985/10^8, 293890540/10^8⟩
theorem cell4831_ok : cell4831.linearCheck = true ∨ cell4831.check = true :=
  Or.inl (by decide +kernel)

def cell4832 : QuadraticCell :=
  ⟨48, ![1, 14, 15, 18, 23], ![18, 174, 186, 222, 282], 6544985/10^8, 281450262/10^8⟩
theorem cell4832_ok : cell4832.linearCheck = true ∨ cell4832.check = true :=
  Or.inl (by decide +kernel)

def cell4833 : QuadraticCell :=
  ⟨48, ![1, 14, 15, 18, 24], ![18, 174, 186, 222, 294], 6544985/10^8, 268617421/10^8⟩
theorem cell4833_ok : cell4833.linearCheck = true ∨ cell4833.check = true :=
  Or.inr (by decide +kernel)

def cell4834 : QuadraticCell :=
  ⟨48, ![1, 14, 15, 19, 22], ![18, 174, 186, 234, 270], 6544985/10^8, 285234473/10^8⟩
theorem cell4834_ok : cell4834.linearCheck = true ∨ cell4834.check = true :=
  Or.inl (by decide +kernel)

def cell4835 : QuadraticCell :=
  ⟨48, ![1, 14, 15, 19, 23], ![18, 174, 186, 234, 282], 6544985/10^8, 272942601/10^8⟩
theorem cell4835_ok : cell4835.linearCheck = true ∨ cell4835.check = true :=
  Or.inr (by decide +kernel)

def cell4836 : QuadraticCell :=
  ⟨48, ![1, 14, 15, 20, 20], ![18, 174, 186, 246, 246], 6544985/10^8, 297980699/10^8⟩
theorem cell4836_ok : cell4836.linearCheck = true ∨ cell4836.check = true :=
  Or.inl (by decide +kernel)

def cell4837 : QuadraticCell :=
  ⟨48, ![1, 14, 15, 20, 21], ![18, 174, 186, 246, 258], 6544985/10^8, 287184552/10^8⟩
theorem cell4837_ok : cell4837.linearCheck = true ∨ cell4837.check = true :=
  Or.inl (by decide +kernel)

def cell4838 : QuadraticCell :=
  ⟨48, ![1, 14, 15, 20, 22], ![18, 174, 186, 246, 270], 6544985/10^8, 275659690/10^8⟩
theorem cell4838_ok : cell4838.linearCheck = true ∨ cell4838.check = true :=
  Or.inr (by decide +kernel)

def cell4839 : QuadraticCell :=
  ⟨48, ![1, 14, 15, 21, 21], ![18, 174, 186, 258, 258], 6544985/10^8, 276585688/10^8⟩
theorem cell4839_ok : cell4839.linearCheck = true ∨ cell4839.check = true :=
  Or.inr (by decide +kernel)

def cell4840 : QuadraticCell :=
  ⟨48, ![1, 14, 15, 40, 44], ![18, 174, 186, 486, 534], 6544985/10^8, 277698797/10^8⟩
theorem cell4840_ok : cell4840.linearCheck = true ∨ cell4840.check = true :=
  Or.inl (by decide +kernel)

def cell4841 : QuadraticCell :=
  ⟨48, ![1, 14, 15, 40, 45], ![18, 174, 186, 486, 546], 6544985/10^8, 286023789/10^8⟩
theorem cell4841_ok : cell4841.linearCheck = true ∨ cell4841.check = true :=
  Or.inl (by decide +kernel)

def cell4842 : QuadraticCell :=
  ⟨48, ![1, 14, 15, 41, 43], ![18, 174, 186, 498, 522], 6544985/10^8, 280493162/10^8⟩
theorem cell4842_ok : cell4842.linearCheck = true ∨ cell4842.check = true :=
  Or.inl (by decide +kernel)

def cell4843 : QuadraticCell :=
  ⟨48, ![1, 14, 15, 41, 44], ![18, 174, 186, 498, 534], 6544985/10^8, 289908355/10^8⟩
theorem cell4843_ok : cell4843.linearCheck = true ∨ cell4843.check = true :=
  Or.inl (by decide +kernel)

def cell4844 : QuadraticCell :=
  ⟨48, ![1, 14, 15, 41, 45], ![18, 174, 186, 498, 546], 6544985/10^8, 298389341/10^8⟩
theorem cell4844_ok : cell4844.linearCheck = true ∨ cell4844.check = true :=
  Or.inl (by decide +kernel)

def cell4845 : QuadraticCell :=
  ⟨48, ![1, 14, 15, 42, 42], ![18, 174, 186, 510, 510], 6544985/10^8, 281444465/10^8⟩
theorem cell4845_ok : cell4845.linearCheck = true ∨ cell4845.check = true :=
  Or.inl (by decide +kernel)

def cell4846 : QuadraticCell :=
  ⟨48, ![1, 14, 15, 42, 43], ![18, 174, 186, 510, 522], 6544985/10^8, 291907367/10^8⟩
theorem cell4846_ok : cell4846.linearCheck = true ∨ cell4846.check = true :=
  Or.inl (by decide +kernel)

def cell4847 : QuadraticCell :=
  ⟨48, ![1, 14, 15, 43, 43], ![18, 174, 186, 522, 522], 6544985/10^8, 302574025/10^8⟩
theorem cell4847_ok : cell4847.linearCheck = true ∨ cell4847.check = true :=
  Or.inl (by decide +kernel)

def cell4848 : QuadraticCell :=
  ⟨48, ![1, 14, 16, 18, 20], ![18, 174, 198, 222, 246], 6544985/10^8, 312303497/10^8⟩
theorem cell4848_ok : cell4848.linearCheck = true ∨ cell4848.check = true :=
  Or.inl (by decide +kernel)

def cell4849 : QuadraticCell :=
  ⟨48, ![1, 14, 16, 18, 21], ![18, 174, 198, 222, 258], 6544985/10^8, 301359605/10^8⟩
theorem cell4849_ok : cell4849.linearCheck = true ∨ cell4849.check = true :=
  Or.inl (by decide +kernel)

def cell4850 : QuadraticCell :=
  ⟨48, ![1, 14, 16, 18, 22], ![18, 174, 198, 222, 270], 6544985/10^8, 289700161/10^8⟩
theorem cell4850_ok : cell4850.linearCheck = true ∨ cell4850.check = true :=
  Or.inl (by decide +kernel)

def cell4851 : QuadraticCell :=
  ⟨48, ![1, 14, 16, 18, 23], ![18, 174, 198, 222, 282], 6544985/10^8, 277447481/10^8⟩
theorem cell4851_ok : cell4851.linearCheck = true ∨ cell4851.check = true :=
  Or.inr (by decide +kernel)

def cell4852 : QuadraticCell :=
  ⟨48, ![1, 14, 16, 19, 20], ![18, 174, 198, 234, 246], 6544985/10^8, 303628036/10^8⟩
theorem cell4852_ok : cell4852.linearCheck = true ∨ cell4852.check = true :=
  Or.inl (by decide +kernel)

def cell4853 : QuadraticCell :=
  ⟨48, ![1, 14, 16, 19, 21], ![18, 174, 198, 234, 258], 6544985/10^8, 292924336/10^8⟩
theorem cell4853_ok : cell4853.linearCheck = true ∨ cell4853.check = true :=
  Or.inl (by decide +kernel)

def cell4854 : QuadraticCell :=
  ⟨48, ![1, 14, 16, 19, 22], ![18, 174, 198, 234, 270], 6544985/10^8, 281477166/10^8⟩
theorem cell4854_ok : cell4854.linearCheck = true ∨ cell4854.check = true :=
  Or.inl (by decide +kernel)

def cell4855 : QuadraticCell :=
  ⟨48, ![1, 14, 16, 19, 23], ![18, 174, 198, 234, 282], 6544985/10^8, 269400586/10^8⟩
theorem cell4855_ok : cell4855.linearCheck = true ∨ cell4855.check = true :=
  Or.inr (by decide +kernel)

def cell4856 : QuadraticCell :=
  ⟨48, ![1, 14, 16, 19, 27], ![18, 174, 198, 234, 330], 6544985/10^8, 217823309/10^8⟩
theorem cell4856_ok : cell4856.linearCheck = true ∨ cell4856.check = true :=
  Or.inr (by decide +kernel)

def cell4857 : QuadraticCell :=
  ⟨48, ![1, 14, 16, 20, 20], ![18, 174, 198, 246, 246], 6544985/10^8, 294017142/10^8⟩
theorem cell4857_ok : cell4857.linearCheck = true ∨ cell4857.check = true :=
  Or.inl (by decide +kernel)

def cell4858 : QuadraticCell :=
  ⟨48, ![1, 14, 16, 20, 21], ![18, 174, 198, 246, 258], 6544985/10^8, 283549008/10^8⟩
theorem cell4858_ok : cell4858.linearCheck = true ∨ cell4858.check = true :=
  Or.inl (by decide +kernel)

def cell4859 : QuadraticCell :=
  ⟨48, ![1, 14, 16, 20, 22], ![18, 174, 198, 246, 270], 6544985/10^8, 272314733/10^8⟩
theorem cell4859_ok : cell4859.linearCheck = true ∨ cell4859.check = true :=
  Or.inr (by decide +kernel)

def cell4860 : QuadraticCell :=
  ⟨48, ![1, 14, 16, 21, 21], ![18, 174, 198, 258, 258], 6544985/10^8, 273306066/10^8⟩
theorem cell4860_ok : cell4860.linearCheck = true ∨ cell4860.check = true :=
  Or.inr (by decide +kernel)

def cell4861 : QuadraticCell :=
  ⟨48, ![1, 14, 16, 22, 25], ![18, 174, 198, 270, 306], 6544985/10^8, 215185391/10^8⟩
theorem cell4861_ok : cell4861.linearCheck = true ∨ cell4861.check = true :=
  Or.inr (by decide +kernel)

def cell4862 : QuadraticCell :=
  ⟨48, ![1, 14, 16, 23, 24], ![18, 174, 198, 282, 294], 6544985/10^8, 216569251/10^8⟩
theorem cell4862_ok : cell4862.linearCheck = true ∨ cell4862.check = true :=
  Or.inr (by decide +kernel)

def cell4863 : QuadraticCell :=
  ⟨48, ![1, 14, 16, 23, 25], ![18, 174, 198, 282, 306], 6544985/10^8, 204083418/10^8⟩
theorem cell4863_ok : cell4863.linearCheck = true ∨ cell4863.check = true :=
  Or.inl (by decide +kernel)

def cell4864 : QuadraticCell :=
  ⟨48, ![1, 14, 16, 40, 45], ![18, 174, 198, 486, 546], 6544985/10^8, 273240324/10^8⟩
theorem cell4864_ok : cell4864.linearCheck = true ∨ cell4864.check = true :=
  Or.inr (by decide +kernel)

def cell4865 : QuadraticCell :=
  ⟨48, ![1, 14, 16, 41, 44], ![18, 174, 198, 498, 534], 6544985/10^8, 277181769/10^8⟩
theorem cell4865_ok : cell4865.linearCheck = true ∨ cell4865.check = true :=
  Or.inr (by decide +kernel)

def cell4866 : QuadraticCell :=
  ⟨48, ![1, 14, 16, 41, 45], ![18, 174, 198, 498, 546], 6544985/10^8, 285565383/10^8⟩
theorem cell4866_ok : cell4866.linearCheck = true ∨ cell4866.check = true :=
  Or.inl (by decide +kernel)

def cell4867 : QuadraticCell :=
  ⟨48, ![1, 14, 16, 42, 43], ![18, 174, 198, 510, 522], 6544985/10^8, 279210679/10^8⟩
theorem cell4867_ok : cell4867.linearCheck = true ∨ cell4867.check = true :=
  Or.inl (by decide +kernel)

def cell4868 : QuadraticCell :=
  ⟨48, ![1, 14, 16, 42, 44], ![18, 174, 198, 510, 534], 6544985/10^8, 288726913/10^8⟩
theorem cell4868_ok : cell4868.linearCheck = true ∨ cell4868.check = true :=
  Or.inl (by decide +kernel)

def cell4869 : QuadraticCell :=
  ⟨48, ![1, 14, 16, 42, 45], ![18, 174, 198, 510, 546], 6544985/10^8, 297316737/10^8⟩
theorem cell4869_ok : cell4869.linearCheck = true ∨ cell4869.check = true :=
  Or.inl (by decide +kernel)

def cell4870 : QuadraticCell :=
  ⟨48, ![1, 14, 16, 43, 43], ![18, 174, 198, 522, 522], 6544985/10^8, 289799200/10^8⟩
theorem cell4870_ok : cell4870.linearCheck = true ∨ cell4870.check = true :=
  Or.inl (by decide +kernel)

def cell4871 : QuadraticCell :=
  ⟨48, ![1, 14, 16, 43, 44], ![18, 174, 198, 522, 534], 6544985/10^8, 299545458/10^8⟩
theorem cell4871_ok : cell4871.linearCheck = true ∨ cell4871.check = true :=
  Or.inl (by decide +kernel)

def cell4872 : QuadraticCell :=
  ⟨48, ![1, 14, 16, 43, 45], ![18, 174, 198, 522, 546], 6544985/10^8, 308369969/10^8⟩
theorem cell4872_ok : cell4872.linearCheck = true ∨ cell4872.check = true :=
  Or.inl (by decide +kernel)

def cell4873 : QuadraticCell :=
  ⟨48, ![1, 14, 17, 18, 20], ![18, 174, 210, 222, 246], 6544985/10^8, 306493343/10^8⟩
theorem cell4873_ok : cell4873.linearCheck = true ∨ cell4873.check = true :=
  Or.inl (by decide +kernel)

def cell4874 : QuadraticCell :=
  ⟨48, ![1, 14, 17, 18, 21], ![18, 174, 210, 222, 258], 6544985/10^8, 295835537/10^8⟩
theorem cell4874_ok : cell4874.linearCheck = true ∨ cell4874.check = true :=
  Or.inl (by decide +kernel)

def cell4875 : QuadraticCell :=
  ⟨48, ![1, 14, 17, 18, 22], ![18, 174, 210, 222, 270], 6544985/10^8, 284427015/10^8⟩
theorem cell4875_ok : cell4875.linearCheck = true ∨ cell4875.check = true :=
  Or.inl (by decide +kernel)

def cell4876 : QuadraticCell :=
  ⟨48, ![1, 14, 17, 18, 23], ![18, 174, 210, 222, 282], 6544985/10^8, 272381395/10^8⟩
theorem cell4876_ok : cell4876.linearCheck = true ∨ cell4876.check = true :=
  Or.inr (by decide +kernel)

def cell4877 : QuadraticCell :=
  ⟨48, ![1, 14, 17, 18, 27], ![18, 174, 210, 222, 330], 6544985/10^8, 220834785/10^8⟩
theorem cell4877_ok : cell4877.linearCheck = true ∨ cell4877.check = true :=
  Or.inr (by decide +kernel)

def cell4878 : QuadraticCell :=
  ⟨48, ![1, 14, 17, 19, 20], ![18, 174, 210, 234, 246], 6544985/10^8, 298203327/10^8⟩
theorem cell4878_ok : cell4878.linearCheck = true ∨ cell4878.check = true :=
  Or.inl (by decide +kernel)

def cell4879 : QuadraticCell :=
  ⟨48, ![1, 14, 17, 19, 21], ![18, 174, 210, 234, 258], 6544985/10^8, 287812900/10^8⟩
theorem cell4879_ok : cell4879.linearCheck = true ∨ cell4879.check = true :=
  Or.inl (by decide +kernel)

def cell4880 : QuadraticCell :=
  ⟨48, ![1, 14, 17, 19, 22], ![18, 174, 210, 234, 270], 6544985/10^8, 276645050/10^8⟩
theorem cell4880_ok : cell4880.linearCheck = true ∨ cell4880.check = true :=
  Or.inr (by decide +kernel)

def cell4881 : QuadraticCell :=
  ⟨48, ![1, 14, 17, 19, 27], ![18, 174, 210, 234, 330], 6544985/10^8, 213520510/10^8⟩
theorem cell4881_ok : cell4881.linearCheck = true ∨ cell4881.check = true :=
  Or.inr (by decide +kernel)

def cell4882 : QuadraticCell :=
  ⟨48, ![1, 14, 17, 20, 20], ![18, 174, 210, 246, 246], 6544985/10^8, 288959299/10^8⟩
theorem cell4882_ok : cell4882.linearCheck = true ∨ cell4882.check = true :=
  Or.inl (by decide +kernel)

def cell4883 : QuadraticCell :=
  ⟨48, ![1, 14, 17, 20, 21], ![18, 174, 210, 246, 258], 6544985/10^8, 278832917/10^8⟩
theorem cell4883_ok : cell4883.linearCheck = true ∨ cell4883.check = true :=
  Or.inl (by decide +kernel)

def cell4884 : QuadraticCell :=
  ⟨48, ![1, 14, 17, 21, 21], ![18, 174, 210, 258, 258], 6544985/10^8, 268961558/10^8⟩
theorem cell4884_ok : cell4884.linearCheck = true ∨ cell4884.check = true :=
  Or.inr (by decide +kernel)

def cell4885 : QuadraticCell :=
  ⟨48, ![1, 14, 17, 21, 25], ![18, 174, 210, 258, 306], 6544985/10^8, 222303891/10^8⟩
theorem cell4885_ok : cell4885.linearCheck = true ∨ cell4885.check = true :=
  Or.inr (by decide +kernel)

def cell4886 : QuadraticCell :=
  ⟨48, ![1, 14, 17, 22, 25], ![18, 174, 210, 270, 306], 6544985/10^8, 212398792/10^8⟩
theorem cell4886_ok : cell4886.linearCheck = true ∨ cell4886.check = true :=
  Or.inr (by decide +kernel)

def cell4887 : QuadraticCell :=
  ⟨48, ![1, 14, 17, 23, 24], ![18, 174, 210, 282, 294], 6544985/10^8, 213966370/10^8⟩
theorem cell4887_ok : cell4887.linearCheck = true ∨ cell4887.check = true :=
  Or.inr (by decide +kernel)

def cell4888 : QuadraticCell :=
  ⟨48, ![1, 14, 17, 23, 25], ![18, 174, 210, 282, 306], 6544985/10^8, 201743677/10^8⟩
theorem cell4888_ok : cell4888.linearCheck = true ∨ cell4888.check = true :=
  Or.inl (by decide +kernel)

def cell4889 : QuadraticCell :=
  ⟨48, ![1, 14, 17, 38, 42], ![18, 174, 210, 462, 510], 6544985/10^8, 209312964/10^8⟩
theorem cell4889_ok : cell4889.linearCheck = true ∨ cell4889.check = true :=
  Or.inl (by decide +kernel)

def cell4890 : QuadraticCell :=
  ⟨48, ![1, 14, 17, 38, 43], ![18, 174, 210, 462, 522], 6544985/10^8, 218819105/10^8⟩
theorem cell4890_ok : cell4890.linearCheck = true ∨ cell4890.check = true :=
  Or.inr (by decide +kernel)

def cell4891 : QuadraticCell :=
  ⟨48, ![1, 14, 17, 40, 40], ![18, 174, 210, 486, 486], 6544985/10^8, 212373222/10^8⟩
theorem cell4891_ok : cell4891.linearCheck = true ∨ cell4891.check = true :=
  Or.inr (by decide +kernel)

def cell4892 : QuadraticCell :=
  ⟨48, ![1, 14, 17, 41, 45], ![18, 174, 210, 498, 546], 6544985/10^8, 273240324/10^8⟩
theorem cell4892_ok : cell4892.linearCheck = true ∨ cell4892.check = true :=
  Or.inr (by decide +kernel)

def cell4893 : QuadraticCell :=
  ⟨48, ![1, 14, 17, 42, 44], ![18, 174, 210, 510, 534], 6544985/10^8, 276465184/10^8⟩
theorem cell4893_ok : cell4893.linearCheck = true ∨ cell4893.check = true :=
  Or.inr (by decide +kernel)

def cell4894 : QuadraticCell :=
  ⟨48, ![1, 14, 17, 42, 45], ![18, 174, 210, 510, 546], 6544985/10^8, 284904634/10^8⟩
theorem cell4894_ok : cell4894.linearCheck = true ∨ cell4894.check = true :=
  Or.inl (by decide +kernel)

def cell4895 : QuadraticCell :=
  ⟨48, ![1, 14, 17, 43, 43], ![18, 174, 210, 522, 522], 6544985/10^8, 277558923/10^8⟩
theorem cell4895_ok : cell4895.linearCheck = true ∨ cell4895.check = true :=
  Or.inr (by decide +kernel)

def cell4896 : QuadraticCell :=
  ⟨48, ![1, 14, 17, 43, 44], ![18, 174, 210, 522, 534], 6544985/10^8, 287170165/10^8⟩
theorem cell4896_ok : cell4896.linearCheck = true ∨ cell4896.check = true :=
  Or.inl (by decide +kernel)

def cell4897 : QuadraticCell :=
  ⟨48, ![1, 14, 17, 43, 45], ![18, 174, 210, 522, 546], 6544985/10^8, 295862978/10^8⟩
theorem cell4897_ok : cell4897.linearCheck = true ∨ cell4897.check = true :=
  Or.inl (by decide +kernel)

def cell4898 : QuadraticCell :=
  ⟨48, ![1, 14, 18, 18, 27], ![18, 174, 222, 222, 330], 6544985/10^8, 215021399/10^8⟩
theorem cell4898_ok : cell4898.linearCheck = true ∨ cell4898.check = true :=
  Or.inr (by decide +kernel)

def cell4899 : QuadraticCell :=
  ⟨48, ![1, 14, 18, 19, 26], ![18, 174, 222, 234, 318], 6544985/10^8, 221397924/10^8⟩
theorem cell4899_ok : cell4899.linearCheck = true ∨ cell4899.check = true :=
  Or.inr (by decide +kernel)

def cell4900 : QuadraticCell :=
  ⟨48, ![1, 14, 18, 19, 27], ![18, 174, 222, 234, 330], 6544985/10^8, 208318232/10^8⟩
theorem cell4900_ok : cell4900.linearCheck = true ∨ cell4900.check = true :=
  Or.inl (by decide +kernel)

def cell4901 : QuadraticCell :=
  ⟨48, ![1, 14, 18, 22, 24], ![18, 174, 222, 270, 294], 6544985/10^8, 220823561/10^8⟩
theorem cell4901_ok : cell4901.linearCheck = true ∨ cell4901.check = true :=
  Or.inr (by decide +kernel)

def cell4902 : QuadraticCell :=
  ⟨48, ![1, 14, 18, 22, 25], ![18, 174, 222, 270, 306], 6544985/10^8, 208709668/10^8⟩
theorem cell4902_ok : cell4902.linearCheck = true ∨ cell4902.check = true :=
  Or.inl (by decide +kernel)

def cell4903 : QuadraticCell :=
  ⟨48, ![1, 14, 18, 23, 23], ![18, 174, 222, 282, 282], 6544985/10^8, 221754272/10^8⟩
theorem cell4903_ok : cell4903.linearCheck = true ∨ cell4903.check = true :=
  Or.inr (by decide +kernel)

def cell4904 : QuadraticCell :=
  ⟨48, ![1, 14, 18, 23, 24], ![18, 174, 222, 282, 294], 6544985/10^8, 210454876/10^8⟩
theorem cell4904_ok : cell4904.linearCheck = true ∨ cell4904.check = true :=
  Or.inl (by decide +kernel)

def cell4905 : QuadraticCell :=
  ⟨48, ![1, 14, 18, 23, 25], ![18, 174, 222, 282, 306], 6544985/10^8, 198540878/10^8⟩
theorem cell4905_ok : cell4905.linearCheck = true ∨ cell4905.check = true :=
  Or.inl (by decide +kernel)

def cell4906 : QuadraticCell :=
  ⟨48, ![1, 14, 19, 19, 26], ![18, 174, 234, 234, 318], 6544985/10^8, 215291494/10^8⟩
theorem cell4906_ok : cell4906.linearCheck = true ∨ cell4906.check = true :=
  Or.inr (by decide +kernel)

def cell4907 : QuadraticCell :=
  ⟨48, ![1, 14, 19, 19, 27], ![18, 174, 234, 234, 330], 6544985/10^8, 202239895/10^8⟩
theorem cell4907_ok : cell4907.linearCheck = true ∨ cell4907.check = true :=
  Or.inl (by decide +kernel)

def cell4908 : QuadraticCell :=
  ⟨48, ![1, 14, 19, 22, 24], ![18, 174, 234, 270, 294], 6544985/10^8, 215944702/10^8⟩
theorem cell4908_ok : cell4908.linearCheck = true ∨ cell4908.check = true :=
  Or.inr (by decide +kernel)

def cell4909 : QuadraticCell :=
  ⟨48, ![1, 14, 19, 22, 25], ![18, 174, 234, 270, 306], 6544985/10^8, 204134197/10^8⟩
theorem cell4909_ok : cell4909.linearCheck = true ∨ cell4909.check = true :=
  Or.inl (by decide +kernel)

def cell4910 : QuadraticCell :=
  ⟨48, ![1, 14, 19, 23, 23], ![18, 174, 234, 282, 282], 6544985/10^8, 216953670/10^8⟩
theorem cell4910_ok : cell4910.linearCheck = true ∨ cell4910.check = true :=
  Or.inr (by decide +kernel)

def cell4911 : QuadraticCell :=
  ⟨48, ![1, 14, 19, 23, 24], ![18, 174, 234, 282, 294], 6544985/10^8, 206050194/10^8⟩
theorem cell4911_ok : cell4911.linearCheck = true ∨ cell4911.check = true :=
  Or.inl (by decide +kernel)

def cell4912 : QuadraticCell :=
  ⟨48, ![1, 14, 19, 23, 25], ![18, 174, 234, 282, 306], 6544985/10^8, 194488775/10^8⟩
theorem cell4912_ok : cell4912.linearCheck = true ∨ cell4912.check = true :=
  Or.inl (by decide +kernel)

def cell4913 : QuadraticCell :=
  ⟨48, ![1, 15, 15, 18, 22], ![18, 186, 186, 222, 270], 6544985/10^8, 291362698/10^8⟩
theorem cell4913_ok : cell4913.linearCheck = true ∨ cell4913.check = true :=
  Or.inl (by decide +kernel)

def cell4914 : QuadraticCell :=
  ⟨48, ![1, 15, 15, 18, 23], ![18, 186, 186, 222, 282], 6544985/10^8, 279116329/10^8⟩
theorem cell4914_ok : cell4914.linearCheck = true ∨ cell4914.check = true :=
  Or.inl (by decide +kernel)

def cell4915 : QuadraticCell :=
  ⟨48, ![1, 15, 15, 19, 22], ![18, 186, 186, 234, 270], 6544985/10^8, 283153025/10^8⟩
theorem cell4915_ok : cell4915.linearCheck = true ∨ cell4915.check = true :=
  Or.inl (by decide +kernel)

def cell4916 : QuadraticCell :=
  ⟨48, ![1, 15, 15, 19, 23], ![18, 186, 186, 234, 282], 6544985/10^8, 271082455/10^8⟩
theorem cell4916_ok : cell4916.linearCheck = true ∨ cell4916.check = true :=
  Or.inr (by decide +kernel)

def cell4917 : QuadraticCell :=
  ⟨48, ![1, 15, 15, 20, 20], ![18, 186, 186, 246, 246], 6544985/10^8, 295686692/10^8⟩
theorem cell4917_ok : cell4917.linearCheck = true ∨ cell4917.check = true :=
  Or.inl (by decide +kernel)

def cell4918 : QuadraticCell :=
  ⟨48, ![1, 15, 15, 20, 21], ![18, 186, 186, 246, 258], 6544985/10^8, 285228095/10^8⟩
theorem cell4918_ok : cell4918.linearCheck = true ∨ cell4918.check = true :=
  Or.inl (by decide +kernel)

def cell4919 : QuadraticCell :=
  ⟨48, ![1, 15, 15, 20, 22], ![18, 186, 186, 246, 270], 6544985/10^8, 274001251/10^8⟩
theorem cell4919_ok : cell4919.linearCheck = true ∨ cell4919.check = true :=
  Or.inr (by decide +kernel)

def cell4920 : QuadraticCell :=
  ⟨48, ![1, 15, 15, 21, 21], ![18, 186, 186, 258, 258], 6544985/10^8, 274994032/10^8⟩
theorem cell4920_ok : cell4920.linearCheck = true ∨ cell4920.check = true :=
  Or.inr (by decide +kernel)

def cell4921 : QuadraticCell :=
  ⟨48, ![1, 15, 15, 41, 44], ![18, 186, 186, 498, 534], 6544985/10^8, 276892142/10^8⟩
theorem cell4921_ok : cell4921.linearCheck = true ∨ cell4921.check = true :=
  Or.inr (by decide +kernel)

def cell4922 : QuadraticCell :=
  ⟨48, ![1, 15, 15, 41, 45], ![18, 186, 186, 498, 546], 6544985/10^8, 285335990/10^8⟩
theorem cell4922_ok : cell4922.linearCheck = true ∨ cell4922.check = true :=
  Or.inl (by decide +kernel)

def cell4923 : QuadraticCell :=
  ⟨48, ![1, 15, 15, 42, 43], ![18, 186, 186, 510, 522], 6544985/10^8, 278904372/10^8⟩
theorem cell4923_ok : cell4923.linearCheck = true ∨ cell4923.check = true :=
  Or.inl (by decide +kernel)

def cell4924 : QuadraticCell :=
  ⟨48, ![1, 15, 15, 43, 43], ![18, 186, 186, 522, 522], 6544985/10^8, 289538287/10^8⟩
theorem cell4924_ok : cell4924.linearCheck = true ∨ cell4924.check = true :=
  Or.inl (by decide +kernel)

def cell4925 : QuadraticCell :=
  ⟨48, ![1, 15, 16, 18, 20], ![18, 186, 198, 222, 246], 6544985/10^8, 309746715/10^8⟩
theorem cell4925_ok : cell4925.linearCheck = true ∨ cell4925.check = true :=
  Or.inl (by decide +kernel)

def cell4926 : QuadraticCell :=
  ⟨48, ![1, 15, 16, 18, 21], ![18, 186, 198, 222, 258], 6544985/10^8, 299113925/10^8⟩
theorem cell4926_ok : cell4926.linearCheck = true ∨ cell4926.check = true :=
  Or.inl (by decide +kernel)

def cell4927 : QuadraticCell :=
  ⟨48, ![1, 15, 16, 18, 22], ![18, 186, 198, 222, 270], 6544985/10^8, 287725622/10^8⟩
theorem cell4927_ok : cell4927.linearCheck = true ∨ cell4927.check = true :=
  Or.inl (by decide +kernel)

def cell4928 : QuadraticCell :=
  ⟨48, ![1, 15, 16, 18, 23], ![18, 186, 198, 222, 282], 6544985/10^8, 275695589/10^8⟩
theorem cell4928_ok : cell4928.linearCheck = true ∨ cell4928.check = true :=
  Or.inr (by decide +kernel)

def cell4929 : QuadraticCell :=
  ⟨48, ![1, 15, 16, 19, 20], ![18, 186, 198, 234, 246], 6544985/10^8, 301489462/10^8⟩
theorem cell4929_ok : cell4929.linearCheck = true ∨ cell4929.check = true :=
  Or.inl (by decide +kernel)

def cell4930 : QuadraticCell :=
  ⟨48, ![1, 15, 16, 19, 21], ![18, 186, 198, 234, 258], 6544985/10^8, 291122919/10^8⟩
theorem cell4930_ok : cell4930.linearCheck = true ∨ cell4930.check = true :=
  Or.inl (by decide +kernel)

def cell4931 : QuadraticCell :=
  ⟨48, ![1, 15, 16, 19, 22], ![18, 186, 198, 234, 270], 6544985/10^8, 279974291/10^8⟩
theorem cell4931_ok : cell4931.linearCheck = true ∨ cell4931.check = true :=
  Or.inl (by decide +kernel)

def cell4932 : QuadraticCell :=
  ⟨48, ![1, 15, 16, 19, 27], ![18, 186, 198, 234, 330], 6544985/10^8, 216883605/10^8⟩
theorem cell4932_ok : cell4932.linearCheck = true ∨ cell4932.check = true :=
  Or.inr (by decide +kernel)

def cell4933 : QuadraticCell :=
  ⟨48, ![1, 15, 16, 20, 20], ![18, 186, 198, 246, 246], 6544985/10^8, 292272957/10^8⟩
theorem cell4933_ok : cell4933.linearCheck = true ∨ cell4933.check = true :=
  Or.inl (by decide +kernel)

def cell4934 : QuadraticCell :=
  ⟨48, ![1, 15, 16, 20, 21], ![18, 186, 198, 246, 258], 6544985/10^8, 282169129/10^8⟩
theorem cell4934_ok : cell4934.linearCheck = true ∨ cell4934.check = true :=
  Or.inl (by decide +kernel)

def cell4935 : QuadraticCell :=
  ⟨48, ![1, 15, 16, 20, 22], ![18, 186, 198, 246, 270], 6544985/10^8, 271261889/10^8⟩
theorem cell4935_ok : cell4935.linearCheck = true ∨ cell4935.check = true :=
  Or.inr (by decide +kernel)

def cell4936 : QuadraticCell :=
  ⟨48, ![1, 15, 16, 21, 21], ![18, 186, 198, 258, 258], 6544985/10^8, 272318855/10^8⟩
theorem cell4936_ok : cell4936.linearCheck = true ∨ cell4936.check = true :=
  Or.inr (by decide +kernel)

def cell4937 : QuadraticCell :=
  ⟨48, ![1, 15, 16, 22, 25], ![18, 186, 198, 270, 306], 6544985/10^8, 215808659/10^8⟩
theorem cell4937_ok : cell4937.linearCheck = true ∨ cell4937.check = true :=
  Or.inr (by decide +kernel)

def cell4938 : QuadraticCell :=
  ⟨48, ![1, 15, 16, 23, 24], ![18, 186, 198, 282, 294], 6544985/10^8, 217378468/10^8⟩
theorem cell4938_ok : cell4938.linearCheck = true ∨ cell4938.check = true :=
  Or.inr (by decide +kernel)

def cell4939 : QuadraticCell :=
  ⟨48, ![1, 15, 16, 23, 25], ![18, 186, 198, 282, 306], 6544985/10^8, 205157912/10^8⟩
theorem cell4939_ok : cell4939.linearCheck = true ∨ cell4939.check = true :=
  Or.inl (by decide +kernel)

def cell4940 : QuadraticCell :=
  ⟨48, ![1, 15, 16, 38, 42], ![18, 186, 198, 462, 510], 6544985/10^8, 208052158/10^8⟩
theorem cell4940_ok : cell4940.linearCheck = true ∨ cell4940.check = true :=
  Or.inl (by decide +kernel)

def cell4941 : QuadraticCell :=
  ⟨48, ![1, 15, 16, 38, 43], ![18, 186, 198, 462, 522], 6544985/10^8, 217691917/10^8⟩
theorem cell4941_ok : cell4941.linearCheck = true ∨ cell4941.check = true :=
  Or.inr (by decide +kernel)

def cell4942 : QuadraticCell :=
  ⟨48, ![1, 15, 16, 40, 40], ![18, 186, 198, 486, 486], 6544985/10^8, 211020679/10^8⟩
theorem cell4942_ok : cell4942.linearCheck = true ∨ cell4942.check = true :=
  Or.inl (by decide +kernel)

def cell4943 : QuadraticCell :=
  ⟨48, ![1, 15, 16, 42, 44], ![18, 186, 198, 510, 534], 6544985/10^8, 275696855/10^8⟩
theorem cell4943_ok : cell4943.linearCheck = true ∨ cell4943.check = true :=
  Or.inr (by decide +kernel)

def cell4944 : QuadraticCell :=
  ⟨48, ![1, 15, 16, 42, 45], ![18, 186, 198, 510, 546], 6544985/10^8, 284254800/10^8⟩
theorem cell4944_ok : cell4944.linearCheck = true ∨ cell4944.check = true :=
  Or.inl (by decide +kernel)

def cell4945 : QuadraticCell :=
  ⟨48, ![1, 15, 16, 43, 43], ![18, 186, 198, 522, 522], 6544985/10^8, 276774698/10^8⟩
theorem cell4945_ok : cell4945.linearCheck = true ∨ cell4945.check = true :=
  Or.inr (by decide +kernel)

def cell4946 : QuadraticCell :=
  ⟨48, ![1, 15, 16, 43, 44], ![18, 186, 198, 522, 534], 6544985/10^8, 286490223/10^8⟩
theorem cell4946_ok : cell4946.linearCheck = true ∨ cell4946.check = true :=
  Or.inl (by decide +kernel)

def cell4947 : QuadraticCell :=
  ⟨48, ![1, 15, 16, 43, 45], ![18, 186, 198, 522, 546], 6544985/10^8, 295295156/10^8⟩
theorem cell4947_ok : cell4947.linearCheck = true ∨ cell4947.check = true :=
  Or.inl (by decide +kernel)

def cell4948 : QuadraticCell :=
  ⟨48, ![1, 15, 17, 18, 20], ![18, 186, 210, 222, 246], 6544985/10^8, 304431055/10^8⟩
theorem cell4948_ok : cell4948.linearCheck = true ∨ cell4948.check = true :=
  Or.inl (by decide +kernel)

def cell4949 : QuadraticCell :=
  ⟨48, ![1, 15, 17, 18, 21], ![18, 186, 210, 222, 258], 6544985/10^8, 294110080/10^8⟩
theorem cell4949_ok : cell4949.linearCheck = true ∨ cell4949.check = true :=
  Or.inl (by decide +kernel)

def cell4950 : QuadraticCell :=
  ⟨48, ![1, 15, 17, 18, 22], ![18, 186, 210, 222, 270], 6544985/10^8, 283000216/10^8⟩
theorem cell4950_ok : cell4950.linearCheck = true ∨ cell4950.check = true :=
  Or.inl (by decide +kernel)

def cell4951 : QuadraticCell :=
  ⟨48, ![1, 15, 17, 18, 23], ![18, 186, 210, 222, 282], 6544985/10^8, 271206789/10^8⟩
theorem cell4951_ok : cell4951.linearCheck = true ∨ cell4951.check = true :=
  Or.inr (by decide +kernel)

def cell4952 : QuadraticCell :=
  ⟨48, ![1, 15, 17, 18, 27], ![18, 186, 210, 222, 330], 6544985/10^8, 219985665/10^8⟩
theorem cell4952_ok : cell4952.linearCheck = true ∨ cell4952.check = true :=
  Or.inr (by decide +kernel)

def cell4953 : QuadraticCell :=
  ⟨48, ![1, 15, 17, 19, 20], ![18, 186, 210, 234, 246], 6544985/10^8, 296583346/10^8⟩
theorem cell4953_ok : cell4953.linearCheck = true ∨ cell4953.check = true :=
  Or.inl (by decide +kernel)

def cell4954 : QuadraticCell :=
  ⟨48, ![1, 15, 17, 19, 21], ![18, 186, 210, 234, 258], 6544985/10^8, 286556622/10^8⟩
theorem cell4954_ok : cell4954.linearCheck = true ∨ cell4954.check = true :=
  Or.inl (by decide +kernel)

def cell4955 : QuadraticCell :=
  ⟨48, ![1, 15, 17, 19, 22], ![18, 186, 210, 234, 270], 6544985/10^8, 275715864/10^8⟩
theorem cell4955_ok : cell4955.linearCheck = true ∨ cell4955.check = true :=
  Or.inr (by decide +kernel)

def cell4956 : QuadraticCell :=
  ⟨48, ![1, 15, 17, 19, 27], ![18, 186, 210, 234, 330], 6544985/10^8, 213337895/10^8⟩
theorem cell4956_ok : cell4956.linearCheck = true ∨ cell4956.check = true :=
  Or.inr (by decide +kernel)

def cell4957 : QuadraticCell :=
  ⟨48, ![1, 15, 17, 20, 20], ![18, 186, 210, 246, 246], 6544985/10^8, 287759314/10^8⟩
theorem cell4957_ok : cell4957.linearCheck = true ∨ cell4957.check = true :=
  Or.inl (by decide +kernel)

def cell4958 : QuadraticCell :=
  ⟨48, ![1, 15, 17, 20, 21], ![18, 186, 210, 246, 258], 6544985/10^8, 278024671/10^8⟩
theorem cell4958_ok : cell4958.linearCheck = true ∨ cell4958.check = true :=
  Or.inl (by decide +kernel)

def cell4959 : QuadraticCell :=
  ⟨48, ![1, 15, 17, 21, 21], ![18, 186, 210, 258, 258], 6544985/10^8, 268574418/10^8⟩
theorem cell4959_ok : cell4959.linearCheck = true ∨ cell4959.check = true :=
  Or.inr (by decide +kernel)

def cell4960 : QuadraticCell :=
  ⟨48, ![1, 15, 17, 21, 25], ![18, 186, 210, 258, 306], 6544985/10^8, 223181245/10^8⟩
theorem cell4960_ok : cell4960.linearCheck = true ∨ cell4960.check = true :=
  Or.inr (by decide +kernel)

def cell4961 : QuadraticCell :=
  ⟨48, ![1, 15, 17, 22, 25], ![18, 186, 210, 270, 306], 6544985/10^8, 213804622/10^8⟩
theorem cell4961_ok : cell4961.linearCheck = true ∨ cell4961.check = true :=
  Or.inr (by decide +kernel)

def cell4962 : QuadraticCell :=
  ⟨48, ![1, 15, 17, 23, 24], ![18, 186, 210, 282, 294], 6544985/10^8, 215553498/10^8⟩
theorem cell4962_ok : cell4962.linearCheck = true ∨ cell4962.check = true :=
  Or.inr (by decide +kernel)

def cell4963 : QuadraticCell :=
  ⟨48, ![1, 15, 17, 23, 25], ![18, 186, 210, 282, 306], 6544985/10^8, 203643767/10^8⟩
theorem cell4963_ok : cell4963.linearCheck = true ∨ cell4963.check = true :=
  Or.inl (by decide +kernel)

def cell4964 : QuadraticCell :=
  ⟨48, ![1, 15, 17, 38, 42], ![18, 186, 210, 462, 510], 6544985/10^8, 196682540/10^8⟩
theorem cell4964_ok : cell4964.linearCheck = true ∨ cell4964.check = true :=
  Or.inl (by decide +kernel)

def cell4965 : QuadraticCell :=
  ⟨48, ![1, 15, 17, 38, 43], ![18, 186, 210, 462, 522], 6544985/10^8, 206052291/10^8⟩
theorem cell4965_ok : cell4965.linearCheck = true ∨ cell4965.check = true :=
  Or.inl (by decide +kernel)

def cell4966 : QuadraticCell :=
  ⟨48, ![1, 15, 17, 39, 42], ![18, 186, 210, 474, 510], 6544985/10^8, 209312964/10^8⟩
theorem cell4966_ok : cell4966.linearCheck = true ∨ cell4966.check = true :=
  Or.inl (by decide +kernel)

def cell4967 : QuadraticCell :=
  ⟨48, ![1, 15, 17, 39, 43], ![18, 186, 210, 474, 522], 6544985/10^8, 218819105/10^8⟩
theorem cell4967_ok : cell4967.linearCheck = true ∨ cell4967.check = true :=
  Or.inr (by decide +kernel)

def cell4968 : QuadraticCell :=
  ⟨48, ![1, 15, 17, 40, 40], ![18, 186, 210, 486, 486], 6544985/10^8, 199849215/10^8⟩
theorem cell4968_ok : cell4968.linearCheck = true ∨ cell4968.check = true :=
  Or.inl (by decide +kernel)

def cell4969 : QuadraticCell :=
  ⟨48, ![1, 15, 17, 40, 41], ![18, 186, 210, 486, 498], 6544985/10^8, 211020679/10^8⟩
theorem cell4969_ok : cell4969.linearCheck = true ∨ cell4969.check = true :=
  Or.inl (by decide +kernel)

def cell4970 : QuadraticCell :=
  ⟨48, ![1, 15, 17, 43, 44], ![18, 186, 210, 522, 534], 6544985/10^8, 274128466/10^8⟩
theorem cell4970_ok : cell4970.linearCheck = true ∨ cell4970.check = true :=
  Or.inr (by decide +kernel)

def cell4971 : QuadraticCell :=
  ⟨48, ![1, 15, 17, 43, 45], ![18, 186, 210, 522, 546], 6544985/10^8, 282794338/10^8⟩
theorem cell4971_ok : cell4971.linearCheck = true ∨ cell4971.check = true :=
  Or.inl (by decide +kernel)

def cell4972 : QuadraticCell :=
  ⟨48, ![1, 15, 18, 18, 27], ![18, 186, 222, 222, 330], 6544985/10^8, 214886131/10^8⟩
theorem cell4972_ok : cell4972.linearCheck = true ∨ cell4972.check = true :=
  Or.inr (by decide +kernel)

def cell4973 : QuadraticCell :=
  ⟨48, ![1, 15, 18, 19, 26], ![18, 186, 222, 234, 318], 6544985/10^8, 221935231/10^8⟩
theorem cell4973_ok : cell4973.linearCheck = true ∨ cell4973.check = true :=
  Or.inr (by decide +kernel)

def cell4974 : QuadraticCell :=
  ⟨48, ![1, 15, 18, 19, 27], ![18, 186, 222, 234, 330], 6544985/10^8, 208889185/10^8⟩
theorem cell4974_ok : cell4974.linearCheck = true ∨ cell4974.check = true :=
  Or.inl (by decide +kernel)

def cell4975 : QuadraticCell :=
  ⟨48, ![1, 15, 18, 22, 24], ![18, 186, 222, 270, 294], 6544985/10^8, 222687679/10^8⟩
theorem cell4975_ok : cell4975.linearCheck = true ∨ cell4975.check = true :=
  Or.inr (by decide +kernel)

def cell4976 : QuadraticCell :=
  ⟨48, ![1, 15, 18, 22, 25], ![18, 186, 222, 270, 306], 6544985/10^8, 210891090/10^8⟩
theorem cell4976_ok : cell4976.linearCheck = true ∨ cell4976.check = true :=
  Or.inl (by decide +kernel)

def cell4977 : QuadraticCell :=
  ⟨48, ![1, 15, 18, 23, 24], ![18, 186, 222, 282, 294], 6544985/10^8, 212812393/10^8⟩
theorem cell4977_ok : cell4977.linearCheck = true ∨ cell4977.check = true :=
  Or.inr (by decide +kernel)

def cell4978 : QuadraticCell :=
  ⟨48, ![1, 15, 18, 23, 25], ![18, 186, 222, 282, 306], 6544985/10^8, 201258315/10^8⟩
theorem cell4978_ok : cell4978.linearCheck = true ∨ cell4978.check = true :=
  Or.inl (by decide +kernel)

def cell4979 : QuadraticCell :=
  ⟨48, ![1, 15, 19, 19, 26], ![18, 186, 234, 234, 318], 6544985/10^8, 216529425/10^8⟩
theorem cell4979_ok : cell4979.linearCheck = true ∨ cell4979.check = true :=
  Or.inr (by decide +kernel)

def cell4980 : QuadraticCell :=
  ⟨48, ![1, 15, 19, 19, 27], ![18, 186, 234, 234, 330], 6544985/10^8, 203557215/10^8⟩
theorem cell4980_ok : cell4980.linearCheck = true ∨ cell4980.check = true :=
  Or.inl (by decide +kernel)

def cell4981 : QuadraticCell :=
  ⟨48, ![1, 15, 19, 22, 24], ![18, 186, 234, 270, 294], 6544985/10^8, 218529701/10^8⟩
theorem cell4981_ok : cell4981.linearCheck = true ∨ cell4981.check = true :=
  Or.inr (by decide +kernel)

def cell4982 : QuadraticCell :=
  ⟨48, ![1, 15, 19, 22, 25], ![18, 186, 234, 270, 306], 6544985/10^8, 207080795/10^8⟩
theorem cell4982_ok : cell4982.linearCheck = true ∨ cell4982.check = true :=
  Or.inl (by decide +kernel)

def cell4983 : QuadraticCell :=
  ⟨48, ![1, 15, 19, 23, 23], ![18, 186, 234, 282, 282], 6544985/10^8, 219618208/10^8⟩
theorem cell4983_ok : cell4983.linearCheck = true ∨ cell4983.check = true :=
  Or.inr (by decide +kernel)

def cell4984 : QuadraticCell :=
  ⟨48, ![1, 15, 19, 23, 24], ![18, 186, 234, 282, 294], 6544985/10^8, 209167160/10^8⟩
theorem cell4984_ok : cell4984.linearCheck = true ∨ cell4984.check = true :=
  Or.inl (by decide +kernel)

def cell4985 : QuadraticCell :=
  ⟨48, ![1, 15, 19, 23, 25], ![18, 186, 234, 282, 306], 6544985/10^8, 198011797/10^8⟩
theorem cell4985_ok : cell4985.linearCheck = true ∨ cell4985.check = true :=
  Or.inl (by decide +kernel)

def cell4986 : QuadraticCell :=
  ⟨48, ![1, 16, 16, 18, 20], ![18, 198, 198, 222, 246], 6544985/10^8, 306048327/10^8⟩
theorem cell4986_ok : cell4986.linearCheck = true ∨ cell4986.check = true :=
  Or.inl (by decide +kernel)

def cell4987 : QuadraticCell :=
  ⟨48, ![1, 16, 16, 18, 21], ![18, 198, 198, 222, 258], 6544985/10^8, 295741748/10^8⟩
theorem cell4987_ok : cell4987.linearCheck = true ∨ cell4987.check = true :=
  Or.inl (by decide +kernel)

def cell4988 : QuadraticCell :=
  ⟨48, ![1, 16, 16, 18, 22], ![18, 198, 198, 222, 270], 6544985/10^8, 284643725/10^8⟩
theorem cell4988_ok : cell4988.linearCheck = true ∨ cell4988.check = true :=
  Or.inl (by decide +kernel)

def cell4989 : QuadraticCell :=
  ⟨48, ![1, 16, 16, 18, 23], ![18, 198, 198, 222, 282], 6544985/10^8, 272859664/10^8⟩
theorem cell4989_ok : cell4989.linearCheck = true ∨ cell4989.check = true :=
  Or.inr (by decide +kernel)

def cell4990 : QuadraticCell :=
  ⟨48, ![1, 16, 16, 19, 20], ![18, 198, 198, 234, 246], 6544985/10^8, 298219053/10^8⟩
theorem cell4990_ok : cell4990.linearCheck = true ∨ cell4990.check = true :=
  Or.inl (by decide +kernel)

def cell4991 : QuadraticCell :=
  ⟨48, ![1, 16, 16, 19, 21], ![18, 198, 198, 234, 258], 6544985/10^8, 288206093/10^8⟩
theorem cell4991_ok : cell4991.linearCheck = true ∨ cell4991.check = true :=
  Or.inl (by decide +kernel)

def part0 : List QuadraticCell := [cell4608, cell4609, cell4610, cell4611, cell4612, cell4613, cell4614, cell4615, cell4616, cell4617, cell4618, cell4619]
theorem part0_ok (c : QuadraticCell) (h : c ∈ part0) : c.linearCheck = true ∨ c.check = true := by
  simp only [part0, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell4608_ok
  · exact cell4609_ok
  · exact cell4610_ok
  · exact cell4611_ok
  · exact cell4612_ok
  · exact cell4613_ok
  · exact cell4614_ok
  · exact cell4615_ok
  · exact cell4616_ok
  · exact cell4617_ok
  · exact cell4618_ok
  · exact cell4619_ok

def part1 : List QuadraticCell := [cell4620, cell4621, cell4622, cell4623, cell4624, cell4625, cell4626, cell4627, cell4628, cell4629, cell4630, cell4631]
theorem part1_ok (c : QuadraticCell) (h : c ∈ part1) : c.linearCheck = true ∨ c.check = true := by
  simp only [part1, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell4620_ok
  · exact cell4621_ok
  · exact cell4622_ok
  · exact cell4623_ok
  · exact cell4624_ok
  · exact cell4625_ok
  · exact cell4626_ok
  · exact cell4627_ok
  · exact cell4628_ok
  · exact cell4629_ok
  · exact cell4630_ok
  · exact cell4631_ok

def part2 : List QuadraticCell := [cell4632, cell4633, cell4634, cell4635, cell4636, cell4637, cell4638, cell4639, cell4640, cell4641, cell4642, cell4643]
theorem part2_ok (c : QuadraticCell) (h : c ∈ part2) : c.linearCheck = true ∨ c.check = true := by
  simp only [part2, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell4632_ok
  · exact cell4633_ok
  · exact cell4634_ok
  · exact cell4635_ok
  · exact cell4636_ok
  · exact cell4637_ok
  · exact cell4638_ok
  · exact cell4639_ok
  · exact cell4640_ok
  · exact cell4641_ok
  · exact cell4642_ok
  · exact cell4643_ok

def part3 : List QuadraticCell := [cell4644, cell4645, cell4646, cell4647, cell4648, cell4649, cell4650, cell4651, cell4652, cell4653, cell4654, cell4655]
theorem part3_ok (c : QuadraticCell) (h : c ∈ part3) : c.linearCheck = true ∨ c.check = true := by
  simp only [part3, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell4644_ok
  · exact cell4645_ok
  · exact cell4646_ok
  · exact cell4647_ok
  · exact cell4648_ok
  · exact cell4649_ok
  · exact cell4650_ok
  · exact cell4651_ok
  · exact cell4652_ok
  · exact cell4653_ok
  · exact cell4654_ok
  · exact cell4655_ok

def part4 : List QuadraticCell := [cell4656, cell4657, cell4658, cell4659, cell4660, cell4661, cell4662, cell4663, cell4664, cell4665, cell4666, cell4667]
theorem part4_ok (c : QuadraticCell) (h : c ∈ part4) : c.linearCheck = true ∨ c.check = true := by
  simp only [part4, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell4656_ok
  · exact cell4657_ok
  · exact cell4658_ok
  · exact cell4659_ok
  · exact cell4660_ok
  · exact cell4661_ok
  · exact cell4662_ok
  · exact cell4663_ok
  · exact cell4664_ok
  · exact cell4665_ok
  · exact cell4666_ok
  · exact cell4667_ok

def part5 : List QuadraticCell := [cell4668, cell4669, cell4670, cell4671, cell4672, cell4673, cell4674, cell4675, cell4676, cell4677, cell4678, cell4679]
theorem part5_ok (c : QuadraticCell) (h : c ∈ part5) : c.linearCheck = true ∨ c.check = true := by
  simp only [part5, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell4668_ok
  · exact cell4669_ok
  · exact cell4670_ok
  · exact cell4671_ok
  · exact cell4672_ok
  · exact cell4673_ok
  · exact cell4674_ok
  · exact cell4675_ok
  · exact cell4676_ok
  · exact cell4677_ok
  · exact cell4678_ok
  · exact cell4679_ok

def part6 : List QuadraticCell := [cell4680, cell4681, cell4682, cell4683, cell4684, cell4685, cell4686, cell4687, cell4688, cell4689, cell4690, cell4691]
theorem part6_ok (c : QuadraticCell) (h : c ∈ part6) : c.linearCheck = true ∨ c.check = true := by
  simp only [part6, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell4680_ok
  · exact cell4681_ok
  · exact cell4682_ok
  · exact cell4683_ok
  · exact cell4684_ok
  · exact cell4685_ok
  · exact cell4686_ok
  · exact cell4687_ok
  · exact cell4688_ok
  · exact cell4689_ok
  · exact cell4690_ok
  · exact cell4691_ok

def part7 : List QuadraticCell := [cell4692, cell4693, cell4694, cell4695, cell4696, cell4697, cell4698, cell4699, cell4700, cell4701, cell4702, cell4703]
theorem part7_ok (c : QuadraticCell) (h : c ∈ part7) : c.linearCheck = true ∨ c.check = true := by
  simp only [part7, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell4692_ok
  · exact cell4693_ok
  · exact cell4694_ok
  · exact cell4695_ok
  · exact cell4696_ok
  · exact cell4697_ok
  · exact cell4698_ok
  · exact cell4699_ok
  · exact cell4700_ok
  · exact cell4701_ok
  · exact cell4702_ok
  · exact cell4703_ok

def part8 : List QuadraticCell := [cell4704, cell4705, cell4706, cell4707, cell4708, cell4709, cell4710, cell4711, cell4712, cell4713, cell4714, cell4715]
theorem part8_ok (c : QuadraticCell) (h : c ∈ part8) : c.linearCheck = true ∨ c.check = true := by
  simp only [part8, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell4704_ok
  · exact cell4705_ok
  · exact cell4706_ok
  · exact cell4707_ok
  · exact cell4708_ok
  · exact cell4709_ok
  · exact cell4710_ok
  · exact cell4711_ok
  · exact cell4712_ok
  · exact cell4713_ok
  · exact cell4714_ok
  · exact cell4715_ok

def part9 : List QuadraticCell := [cell4716, cell4717, cell4718, cell4719, cell4720, cell4721, cell4722, cell4723, cell4724, cell4725, cell4726, cell4727]
theorem part9_ok (c : QuadraticCell) (h : c ∈ part9) : c.linearCheck = true ∨ c.check = true := by
  simp only [part9, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell4716_ok
  · exact cell4717_ok
  · exact cell4718_ok
  · exact cell4719_ok
  · exact cell4720_ok
  · exact cell4721_ok
  · exact cell4722_ok
  · exact cell4723_ok
  · exact cell4724_ok
  · exact cell4725_ok
  · exact cell4726_ok
  · exact cell4727_ok

def part10 : List QuadraticCell := [cell4728, cell4729, cell4730, cell4731, cell4732, cell4733, cell4734, cell4735, cell4736, cell4737, cell4738, cell4739]
theorem part10_ok (c : QuadraticCell) (h : c ∈ part10) : c.linearCheck = true ∨ c.check = true := by
  simp only [part10, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell4728_ok
  · exact cell4729_ok
  · exact cell4730_ok
  · exact cell4731_ok
  · exact cell4732_ok
  · exact cell4733_ok
  · exact cell4734_ok
  · exact cell4735_ok
  · exact cell4736_ok
  · exact cell4737_ok
  · exact cell4738_ok
  · exact cell4739_ok

def part11 : List QuadraticCell := [cell4740, cell4741, cell4742, cell4743, cell4744, cell4745, cell4746, cell4747, cell4748, cell4749, cell4750, cell4751]
theorem part11_ok (c : QuadraticCell) (h : c ∈ part11) : c.linearCheck = true ∨ c.check = true := by
  simp only [part11, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell4740_ok
  · exact cell4741_ok
  · exact cell4742_ok
  · exact cell4743_ok
  · exact cell4744_ok
  · exact cell4745_ok
  · exact cell4746_ok
  · exact cell4747_ok
  · exact cell4748_ok
  · exact cell4749_ok
  · exact cell4750_ok
  · exact cell4751_ok

def part12 : List QuadraticCell := [cell4752, cell4753, cell4754, cell4755, cell4756, cell4757, cell4758, cell4759, cell4760, cell4761, cell4762, cell4763]
theorem part12_ok (c : QuadraticCell) (h : c ∈ part12) : c.linearCheck = true ∨ c.check = true := by
  simp only [part12, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell4752_ok
  · exact cell4753_ok
  · exact cell4754_ok
  · exact cell4755_ok
  · exact cell4756_ok
  · exact cell4757_ok
  · exact cell4758_ok
  · exact cell4759_ok
  · exact cell4760_ok
  · exact cell4761_ok
  · exact cell4762_ok
  · exact cell4763_ok

def part13 : List QuadraticCell := [cell4764, cell4765, cell4766, cell4767, cell4768, cell4769, cell4770, cell4771, cell4772, cell4773, cell4774, cell4775]
theorem part13_ok (c : QuadraticCell) (h : c ∈ part13) : c.linearCheck = true ∨ c.check = true := by
  simp only [part13, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell4764_ok
  · exact cell4765_ok
  · exact cell4766_ok
  · exact cell4767_ok
  · exact cell4768_ok
  · exact cell4769_ok
  · exact cell4770_ok
  · exact cell4771_ok
  · exact cell4772_ok
  · exact cell4773_ok
  · exact cell4774_ok
  · exact cell4775_ok

def part14 : List QuadraticCell := [cell4776, cell4777, cell4778, cell4779, cell4780, cell4781, cell4782, cell4783, cell4784, cell4785, cell4786, cell4787]
theorem part14_ok (c : QuadraticCell) (h : c ∈ part14) : c.linearCheck = true ∨ c.check = true := by
  simp only [part14, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell4776_ok
  · exact cell4777_ok
  · exact cell4778_ok
  · exact cell4779_ok
  · exact cell4780_ok
  · exact cell4781_ok
  · exact cell4782_ok
  · exact cell4783_ok
  · exact cell4784_ok
  · exact cell4785_ok
  · exact cell4786_ok
  · exact cell4787_ok

def part15 : List QuadraticCell := [cell4788, cell4789, cell4790, cell4791, cell4792, cell4793, cell4794, cell4795, cell4796, cell4797, cell4798, cell4799]
theorem part15_ok (c : QuadraticCell) (h : c ∈ part15) : c.linearCheck = true ∨ c.check = true := by
  simp only [part15, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell4788_ok
  · exact cell4789_ok
  · exact cell4790_ok
  · exact cell4791_ok
  · exact cell4792_ok
  · exact cell4793_ok
  · exact cell4794_ok
  · exact cell4795_ok
  · exact cell4796_ok
  · exact cell4797_ok
  · exact cell4798_ok
  · exact cell4799_ok

def part16 : List QuadraticCell := [cell4800, cell4801, cell4802, cell4803, cell4804, cell4805, cell4806, cell4807, cell4808, cell4809, cell4810, cell4811]
theorem part16_ok (c : QuadraticCell) (h : c ∈ part16) : c.linearCheck = true ∨ c.check = true := by
  simp only [part16, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell4800_ok
  · exact cell4801_ok
  · exact cell4802_ok
  · exact cell4803_ok
  · exact cell4804_ok
  · exact cell4805_ok
  · exact cell4806_ok
  · exact cell4807_ok
  · exact cell4808_ok
  · exact cell4809_ok
  · exact cell4810_ok
  · exact cell4811_ok

def part17 : List QuadraticCell := [cell4812, cell4813, cell4814, cell4815, cell4816, cell4817, cell4818, cell4819, cell4820, cell4821, cell4822, cell4823]
theorem part17_ok (c : QuadraticCell) (h : c ∈ part17) : c.linearCheck = true ∨ c.check = true := by
  simp only [part17, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell4812_ok
  · exact cell4813_ok
  · exact cell4814_ok
  · exact cell4815_ok
  · exact cell4816_ok
  · exact cell4817_ok
  · exact cell4818_ok
  · exact cell4819_ok
  · exact cell4820_ok
  · exact cell4821_ok
  · exact cell4822_ok
  · exact cell4823_ok

def part18 : List QuadraticCell := [cell4824, cell4825, cell4826, cell4827, cell4828, cell4829, cell4830, cell4831, cell4832, cell4833, cell4834, cell4835]
theorem part18_ok (c : QuadraticCell) (h : c ∈ part18) : c.linearCheck = true ∨ c.check = true := by
  simp only [part18, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell4824_ok
  · exact cell4825_ok
  · exact cell4826_ok
  · exact cell4827_ok
  · exact cell4828_ok
  · exact cell4829_ok
  · exact cell4830_ok
  · exact cell4831_ok
  · exact cell4832_ok
  · exact cell4833_ok
  · exact cell4834_ok
  · exact cell4835_ok

def part19 : List QuadraticCell := [cell4836, cell4837, cell4838, cell4839, cell4840, cell4841, cell4842, cell4843, cell4844, cell4845, cell4846, cell4847]
theorem part19_ok (c : QuadraticCell) (h : c ∈ part19) : c.linearCheck = true ∨ c.check = true := by
  simp only [part19, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell4836_ok
  · exact cell4837_ok
  · exact cell4838_ok
  · exact cell4839_ok
  · exact cell4840_ok
  · exact cell4841_ok
  · exact cell4842_ok
  · exact cell4843_ok
  · exact cell4844_ok
  · exact cell4845_ok
  · exact cell4846_ok
  · exact cell4847_ok

def part20 : List QuadraticCell := [cell4848, cell4849, cell4850, cell4851, cell4852, cell4853, cell4854, cell4855, cell4856, cell4857, cell4858, cell4859]
theorem part20_ok (c : QuadraticCell) (h : c ∈ part20) : c.linearCheck = true ∨ c.check = true := by
  simp only [part20, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell4848_ok
  · exact cell4849_ok
  · exact cell4850_ok
  · exact cell4851_ok
  · exact cell4852_ok
  · exact cell4853_ok
  · exact cell4854_ok
  · exact cell4855_ok
  · exact cell4856_ok
  · exact cell4857_ok
  · exact cell4858_ok
  · exact cell4859_ok

def part21 : List QuadraticCell := [cell4860, cell4861, cell4862, cell4863, cell4864, cell4865, cell4866, cell4867, cell4868, cell4869, cell4870, cell4871]
theorem part21_ok (c : QuadraticCell) (h : c ∈ part21) : c.linearCheck = true ∨ c.check = true := by
  simp only [part21, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell4860_ok
  · exact cell4861_ok
  · exact cell4862_ok
  · exact cell4863_ok
  · exact cell4864_ok
  · exact cell4865_ok
  · exact cell4866_ok
  · exact cell4867_ok
  · exact cell4868_ok
  · exact cell4869_ok
  · exact cell4870_ok
  · exact cell4871_ok

def part22 : List QuadraticCell := [cell4872, cell4873, cell4874, cell4875, cell4876, cell4877, cell4878, cell4879, cell4880, cell4881, cell4882, cell4883]
theorem part22_ok (c : QuadraticCell) (h : c ∈ part22) : c.linearCheck = true ∨ c.check = true := by
  simp only [part22, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell4872_ok
  · exact cell4873_ok
  · exact cell4874_ok
  · exact cell4875_ok
  · exact cell4876_ok
  · exact cell4877_ok
  · exact cell4878_ok
  · exact cell4879_ok
  · exact cell4880_ok
  · exact cell4881_ok
  · exact cell4882_ok
  · exact cell4883_ok

def part23 : List QuadraticCell := [cell4884, cell4885, cell4886, cell4887, cell4888, cell4889, cell4890, cell4891, cell4892, cell4893, cell4894, cell4895]
theorem part23_ok (c : QuadraticCell) (h : c ∈ part23) : c.linearCheck = true ∨ c.check = true := by
  simp only [part23, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell4884_ok
  · exact cell4885_ok
  · exact cell4886_ok
  · exact cell4887_ok
  · exact cell4888_ok
  · exact cell4889_ok
  · exact cell4890_ok
  · exact cell4891_ok
  · exact cell4892_ok
  · exact cell4893_ok
  · exact cell4894_ok
  · exact cell4895_ok

def part24 : List QuadraticCell := [cell4896, cell4897, cell4898, cell4899, cell4900, cell4901, cell4902, cell4903, cell4904, cell4905, cell4906, cell4907]
theorem part24_ok (c : QuadraticCell) (h : c ∈ part24) : c.linearCheck = true ∨ c.check = true := by
  simp only [part24, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell4896_ok
  · exact cell4897_ok
  · exact cell4898_ok
  · exact cell4899_ok
  · exact cell4900_ok
  · exact cell4901_ok
  · exact cell4902_ok
  · exact cell4903_ok
  · exact cell4904_ok
  · exact cell4905_ok
  · exact cell4906_ok
  · exact cell4907_ok

def part25 : List QuadraticCell := [cell4908, cell4909, cell4910, cell4911, cell4912, cell4913, cell4914, cell4915, cell4916, cell4917, cell4918, cell4919]
theorem part25_ok (c : QuadraticCell) (h : c ∈ part25) : c.linearCheck = true ∨ c.check = true := by
  simp only [part25, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell4908_ok
  · exact cell4909_ok
  · exact cell4910_ok
  · exact cell4911_ok
  · exact cell4912_ok
  · exact cell4913_ok
  · exact cell4914_ok
  · exact cell4915_ok
  · exact cell4916_ok
  · exact cell4917_ok
  · exact cell4918_ok
  · exact cell4919_ok

def part26 : List QuadraticCell := [cell4920, cell4921, cell4922, cell4923, cell4924, cell4925, cell4926, cell4927, cell4928, cell4929, cell4930, cell4931]
theorem part26_ok (c : QuadraticCell) (h : c ∈ part26) : c.linearCheck = true ∨ c.check = true := by
  simp only [part26, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell4920_ok
  · exact cell4921_ok
  · exact cell4922_ok
  · exact cell4923_ok
  · exact cell4924_ok
  · exact cell4925_ok
  · exact cell4926_ok
  · exact cell4927_ok
  · exact cell4928_ok
  · exact cell4929_ok
  · exact cell4930_ok
  · exact cell4931_ok

def part27 : List QuadraticCell := [cell4932, cell4933, cell4934, cell4935, cell4936, cell4937, cell4938, cell4939, cell4940, cell4941, cell4942, cell4943]
theorem part27_ok (c : QuadraticCell) (h : c ∈ part27) : c.linearCheck = true ∨ c.check = true := by
  simp only [part27, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell4932_ok
  · exact cell4933_ok
  · exact cell4934_ok
  · exact cell4935_ok
  · exact cell4936_ok
  · exact cell4937_ok
  · exact cell4938_ok
  · exact cell4939_ok
  · exact cell4940_ok
  · exact cell4941_ok
  · exact cell4942_ok
  · exact cell4943_ok

def part28 : List QuadraticCell := [cell4944, cell4945, cell4946, cell4947, cell4948, cell4949, cell4950, cell4951, cell4952, cell4953, cell4954, cell4955]
theorem part28_ok (c : QuadraticCell) (h : c ∈ part28) : c.linearCheck = true ∨ c.check = true := by
  simp only [part28, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell4944_ok
  · exact cell4945_ok
  · exact cell4946_ok
  · exact cell4947_ok
  · exact cell4948_ok
  · exact cell4949_ok
  · exact cell4950_ok
  · exact cell4951_ok
  · exact cell4952_ok
  · exact cell4953_ok
  · exact cell4954_ok
  · exact cell4955_ok

def part29 : List QuadraticCell := [cell4956, cell4957, cell4958, cell4959, cell4960, cell4961, cell4962, cell4963, cell4964, cell4965, cell4966, cell4967]
theorem part29_ok (c : QuadraticCell) (h : c ∈ part29) : c.linearCheck = true ∨ c.check = true := by
  simp only [part29, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell4956_ok
  · exact cell4957_ok
  · exact cell4958_ok
  · exact cell4959_ok
  · exact cell4960_ok
  · exact cell4961_ok
  · exact cell4962_ok
  · exact cell4963_ok
  · exact cell4964_ok
  · exact cell4965_ok
  · exact cell4966_ok
  · exact cell4967_ok

def part30 : List QuadraticCell := [cell4968, cell4969, cell4970, cell4971, cell4972, cell4973, cell4974, cell4975, cell4976, cell4977, cell4978, cell4979]
theorem part30_ok (c : QuadraticCell) (h : c ∈ part30) : c.linearCheck = true ∨ c.check = true := by
  simp only [part30, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell4968_ok
  · exact cell4969_ok
  · exact cell4970_ok
  · exact cell4971_ok
  · exact cell4972_ok
  · exact cell4973_ok
  · exact cell4974_ok
  · exact cell4975_ok
  · exact cell4976_ok
  · exact cell4977_ok
  · exact cell4978_ok
  · exact cell4979_ok

def part31 : List QuadraticCell := [cell4980, cell4981, cell4982, cell4983, cell4984, cell4985, cell4986, cell4987, cell4988, cell4989, cell4990, cell4991]
theorem part31_ok (c : QuadraticCell) (h : c ∈ part31) : c.linearCheck = true ∨ c.check = true := by
  simp only [part31, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell4980_ok
  · exact cell4981_ok
  · exact cell4982_ok
  · exact cell4983_ok
  · exact cell4984_ok
  · exact cell4985_ok
  · exact cell4986_ok
  · exact cell4987_ok
  · exact cell4988_ok
  · exact cell4989_ok
  · exact cell4990_ok
  · exact cell4991_ok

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
end Profiles48_4608_4992
end QatlibOpenQuestions.MUB6.TaoPhaseGrid

#print axioms QatlibOpenQuestions.MUB6.TaoPhaseGrid.Profiles48_4608_4992.all_physical
