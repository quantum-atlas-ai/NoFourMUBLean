module

public import QatlibOpenQuestions.OpenQuestions.MUB6.TaoLinearCells
import Lean.Util.CollectAxioms

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace QatlibOpenQuestions.MUB6.TaoPhaseGrid
namespace Profiles96_4608_4992

def cell4608 : QuadraticCell :=
  ⟨96, ![12, 13, 37, 77, 77], ![75, 81, 225, 465, 465], 3272493/10^8, 226508404/10^8⟩
theorem cell4608_ok : cell4608.linearCheck = true ∨ cell4608.check = true :=
  Or.inl (by decide +kernel)

def cell4609 : QuadraticCell :=
  ⟨96, ![12, 14, 33, 76, 76], ![75, 87, 201, 459, 459], 3272493/10^8, 230683905/10^8⟩
theorem cell4609_ok : cell4609.linearCheck = true ∨ cell4609.check = true :=
  Or.inr (by decide +kernel)

def cell4610 : QuadraticCell :=
  ⟨96, ![12, 14, 34, 76, 76], ![75, 87, 207, 459, 459], 3272493/10^8, 224844581/10^8⟩
theorem cell4610_ok : cell4610.linearCheck = true ∨ cell4610.check = true :=
  Or.inl (by decide +kernel)

def cell4611 : QuadraticCell :=
  ⟨96, ![12, 14, 35, 76, 76], ![75, 87, 213, 459, 459], 3272493/10^8, 219258617/10^8⟩
theorem cell4611_ok : cell4611.linearCheck = true ∨ cell4611.check = true :=
  Or.inl (by decide +kernel)

def cell4612 : QuadraticCell :=
  ⟨96, ![12, 14, 35, 76, 77], ![75, 87, 213, 459, 465], 3272493/10^8, 225718278/10^8⟩
theorem cell4612_ok : cell4612.linearCheck = true ∨ cell4612.check = true :=
  Or.inl (by decide +kernel)

def cell4613 : QuadraticCell :=
  ⟨96, ![12, 14, 36, 76, 78], ![75, 87, 219, 459, 471], 3272493/10^8, 226771417/10^8⟩
theorem cell4613_ok : cell4613.linearCheck = true ∨ cell4613.check = true :=
  Or.inl (by decide +kernel)

def cell4614 : QuadraticCell :=
  ⟨96, ![12, 14, 37, 76, 78], ![75, 87, 225, 459, 471], 3272493/10^8, 221772576/10^8⟩
theorem cell4614_ok : cell4614.linearCheck = true ∨ cell4614.check = true :=
  Or.inl (by decide +kernel)

def cell4615 : QuadraticCell :=
  ⟨96, ![12, 14, 37, 76, 79], ![75, 87, 225, 459, 477], 3272493/10^8, 227997035/10^8⟩
theorem cell4615_ok : cell4615.linearCheck = true ∨ cell4615.check = true :=
  Or.inl (by decide +kernel)

def cell4616 : QuadraticCell :=
  ⟨96, ![12, 14, 37, 77, 78], ![75, 87, 225, 465, 471], 3272493/10^8, 228205168/10^8⟩
theorem cell4616_ok : cell4616.linearCheck = true ∨ cell4616.check = true :=
  Or.inl (by decide +kernel)

def cell4617 : QuadraticCell :=
  ⟨96, ![12, 15, 33, 76, 76], ![75, 93, 201, 459, 459], 3272493/10^8, 226086663/10^8⟩
theorem cell4617_ok : cell4617.linearCheck = true ∨ cell4617.check = true :=
  Or.inl (by decide +kernel)

def cell4618 : QuadraticCell :=
  ⟨96, ![12, 15, 34, 76, 76], ![75, 93, 207, 459, 459], 3272493/10^8, 220187942/10^8⟩
theorem cell4618_ok : cell4618.linearCheck = true ∨ cell4618.check = true :=
  Or.inl (by decide +kernel)

def cell4619 : QuadraticCell :=
  ⟨96, ![12, 15, 34, 76, 77], ![75, 93, 207, 459, 465], 3272493/10^8, 226680651/10^8⟩
theorem cell4619_ok : cell4619.linearCheck = true ∨ cell4619.check = true :=
  Or.inl (by decide +kernel)

def cell4620 : QuadraticCell :=
  ⟨96, ![12, 15, 35, 76, 76], ![75, 93, 213, 459, 459], 3272493/10^8, 214532401/10^8⟩
theorem cell4620_ok : cell4620.linearCheck = true ∨ cell4620.check = true :=
  Or.inl (by decide +kernel)

def cell4621 : QuadraticCell :=
  ⟨96, ![12, 15, 35, 76, 77], ![75, 93, 213, 459, 465], 3272493/10^8, 221012251/10^8⟩
theorem cell4621_ok : cell4621.linearCheck = true ∨ cell4621.check = true :=
  Or.inl (by decide +kernel)

def cell4622 : QuadraticCell :=
  ⟨96, ![12, 15, 35, 77, 77], ![75, 93, 213, 465, 465], 3272493/10^8, 227495763/10^8⟩
theorem cell4622_ok : cell4622.linearCheck = true ∨ cell4622.check = true :=
  Or.inl (by decide +kernel)

def cell4623 : QuadraticCell :=
  ⟨96, ![12, 15, 36, 76, 78], ![75, 93, 219, 459, 471], 3272493/10^8, 222018191/10^8⟩
theorem cell4623_ok : cell4623.linearCheck = true ∨ cell4623.check = true :=
  Or.inl (by decide +kernel)

def cell4624 : QuadraticCell :=
  ⟨96, ![12, 15, 36, 76, 79], ![75, 93, 219, 459, 477], 3272493/10^8, 228315465/10^8⟩
theorem cell4624_ok : cell4624.linearCheck = true ∨ cell4624.check = true :=
  Or.inl (by decide +kernel)

def cell4625 : QuadraticCell :=
  ⟨96, ![12, 15, 36, 77, 78], ![75, 93, 219, 465, 471], 3272493/10^8, 228492085/10^8⟩
theorem cell4625_ok : cell4625.linearCheck = true ∨ cell4625.check = true :=
  Or.inl (by decide +kernel)

def cell4626 : QuadraticCell :=
  ⟨96, ![12, 15, 37, 76, 78], ![75, 93, 225, 459, 471], 3272493/10^8, 216935603/10^8⟩
theorem cell4626_ok : cell4626.linearCheck = true ∨ cell4626.check = true :=
  Or.inl (by decide +kernel)

def cell4627 : QuadraticCell :=
  ⟨96, ![12, 15, 37, 76, 79], ![75, 93, 225, 459, 477], 3272493/10^8, 223199029/10^8⟩
theorem cell4627_ok : cell4627.linearCheck = true ∨ cell4627.check = true :=
  Or.inl (by decide +kernel)

def cell4628 : QuadraticCell :=
  ⟨96, ![12, 15, 37, 77, 78], ![75, 93, 225, 465, 471], 3272493/10^8, 223390784/10^8⟩
theorem cell4628_ok : cell4628.linearCheck = true ∨ cell4628.check = true :=
  Or.inl (by decide +kernel)

def cell4629 : QuadraticCell :=
  ⟨96, ![12, 15, 37, 77, 79], ![75, 93, 225, 465, 477], 3272493/10^8, 229663022/10^8⟩
theorem cell4629_ok : cell4629.linearCheck = true ∨ cell4629.check = true :=
  Or.inr (by decide +kernel)

def cell4630 : QuadraticCell :=
  ⟨96, ![13, 13, 30, 74, 74], ![81, 81, 183, 447, 447], 3272493/10^8, 223482121/10^8⟩
theorem cell4630_ok : cell4630.linearCheck = true ∨ cell4630.check = true :=
  Or.inl (by decide +kernel)

def cell4631 : QuadraticCell :=
  ⟨96, ![13, 13, 30, 74, 75], ![81, 81, 183, 447, 453], 3272493/10^8, 230024432/10^8⟩
theorem cell4631_ok : cell4631.linearCheck = true ∨ cell4631.check = true :=
  Or.inr (by decide +kernel)

def cell4632 : QuadraticCell :=
  ⟨96, ![13, 13, 30, 77, 77], ![81, 81, 183, 465, 465], 3272493/10^8, 262657159/10^8⟩
theorem cell4632_ok : cell4632.linearCheck = true ∨ cell4632.check = true :=
  Or.inl (by decide +kernel)

def cell4633 : QuadraticCell :=
  ⟨96, ![13, 13, 31, 74, 74], ![81, 81, 189, 447, 447], 3272493/10^8, 217131485/10^8⟩
theorem cell4633_ok : cell4633.linearCheck = true ∨ cell4633.check = true :=
  Or.inl (by decide +kernel)

def cell4634 : QuadraticCell :=
  ⟨96, ![13, 13, 31, 74, 75], ![81, 81, 189, 447, 453], 3272493/10^8, 223674624/10^8⟩
theorem cell4634_ok : cell4634.linearCheck = true ∨ cell4634.check = true :=
  Or.inl (by decide +kernel)

def cell4635 : QuadraticCell :=
  ⟨96, ![13, 13, 31, 74, 76], ![81, 81, 189, 447, 459], 3272493/10^8, 230210086/10^8⟩
theorem cell4635_ok : cell4635.linearCheck = true ∨ cell4635.check = true :=
  Or.inr (by decide +kernel)

def cell4636 : QuadraticCell :=
  ⟨96, ![13, 13, 31, 75, 75], ![81, 81, 189, 453, 453], 3272493/10^8, 230217802/10^8⟩
theorem cell4636_ok : cell4636.linearCheck = true ∨ cell4636.check = true :=
  Or.inr (by decide +kernel)

def cell4637 : QuadraticCell :=
  ⟨96, ![13, 13, 32, 72, 76], ![81, 81, 195, 435, 459], 3272493/10^8, 210986062/10^8⟩
theorem cell4637_ok : cell4637.linearCheck = true ∨ cell4637.check = true :=
  Or.inl (by decide +kernel)

def cell4638 : QuadraticCell :=
  ⟨96, ![13, 13, 32, 72, 77], ![81, 81, 195, 435, 465], 3272493/10^8, 217485935/10^8⟩
theorem cell4638_ok : cell4638.linearCheck = true ∨ cell4638.check = true :=
  Or.inl (by decide +kernel)

def cell4639 : QuadraticCell :=
  ⟨96, ![13, 13, 32, 73, 76], ![81, 81, 195, 441, 459], 3272493/10^8, 217464119/10^8⟩
theorem cell4639_ok : cell4639.linearCheck = true ∨ cell4639.check = true :=
  Or.inl (by decide +kernel)

def cell4640 : QuadraticCell :=
  ⟨96, ![13, 13, 32, 73, 77], ![81, 81, 195, 441, 465], 3272493/10^8, 223960669/10^8⟩
theorem cell4640_ok : cell4640.linearCheck = true ∨ cell4640.check = true :=
  Or.inl (by decide +kernel)

def cell4641 : QuadraticCell :=
  ⟨96, ![13, 13, 32, 74, 74], ![81, 81, 195, 447, 447], 3272493/10^8, 210914497/10^8⟩
theorem cell4641_ok : cell4641.linearCheck = true ∨ cell4641.check = true :=
  Or.inl (by decide +kernel)

def cell4642 : QuadraticCell :=
  ⟨96, ![13, 13, 32, 74, 75], ![81, 81, 195, 447, 453], 3272493/10^8, 217458232/10^8⟩
theorem cell4642_ok : cell4642.linearCheck = true ∨ cell4642.check = true :=
  Or.inl (by decide +kernel)

def cell4643 : QuadraticCell :=
  ⟨96, ![13, 13, 32, 74, 76], ![81, 81, 195, 447, 459], 3272493/10^8, 223990410/10^8⟩
theorem cell4643_ok : cell4643.linearCheck = true ∨ cell4643.check = true :=
  Or.inl (by decide +kernel)

def cell4644 : QuadraticCell :=
  ⟨96, ![13, 13, 32, 74, 77], ![81, 81, 195, 447, 465], 3272493/10^8, 230485227/10^8⟩
theorem cell4644_ok : cell4644.linearCheck = true ∨ cell4644.check = true :=
  Or.inr (by decide +kernel)

def cell4645 : QuadraticCell :=
  ⟨96, ![13, 13, 32, 75, 75], ![81, 81, 195, 453, 453], 3272493/10^8, 224001972/10^8⟩
theorem cell4645_ok : cell4645.linearCheck = true ∨ cell4645.check = true :=
  Or.inl (by decide +kernel)

def cell4646 : QuadraticCell :=
  ⟨96, ![13, 13, 32, 75, 76], ![81, 81, 195, 453, 459], 3272493/10^8, 230534085/10^8⟩
theorem cell4646_ok : cell4646.linearCheck = true ∨ cell4646.check = true :=
  Or.inr (by decide +kernel)

def cell4647 : QuadraticCell :=
  ⟨96, ![13, 13, 32, 77, 79], ![81, 81, 195, 465, 477], 3272493/10^8, 262856548/10^8⟩
theorem cell4647_ok : cell4647.linearCheck = true ∨ cell4647.check = true :=
  Or.inl (by decide +kernel)

def cell4648 : QuadraticCell :=
  ⟨96, ![13, 13, 32, 78, 78], ![81, 81, 195, 471, 471], 3272493/10^8, 262943614/10^8⟩
theorem cell4648_ok : cell4648.linearCheck = true ∨ cell4648.check = true :=
  Or.inl (by decide +kernel)

def cell4649 : QuadraticCell :=
  ⟨96, ![13, 13, 32, 78, 79], ![81, 81, 195, 471, 477], 3272493/10^8, 269306974/10^8⟩
theorem cell4649_ok : cell4649.linearCheck = true ∨ cell4649.check = true :=
  Or.inl (by decide +kernel)

def cell4650 : QuadraticCell :=
  ⟨96, ![13, 13, 32, 79, 79], ![81, 81, 195, 477, 477], 3272493/10^8, 275678783/10^8⟩
theorem cell4650_ok : cell4650.linearCheck = true ∨ cell4650.check = true :=
  Or.inl (by decide +kernel)

def cell4651 : QuadraticCell :=
  ⟨96, ![13, 13, 33, 72, 76], ![81, 81, 201, 435, 459], 3272493/10^8, 204922264/10^8⟩
theorem cell4651_ok : cell4651.linearCheck = true ∨ cell4651.check = true :=
  Or.inl (by decide +kernel)

def cell4652 : QuadraticCell :=
  ⟨96, ![13, 13, 33, 72, 77], ![81, 81, 201, 435, 465], 3272493/10^8, 211412920/10^8⟩
theorem cell4652_ok : cell4652.linearCheck = true ∨ cell4652.check = true :=
  Or.inl (by decide +kernel)

def cell4653 : QuadraticCell :=
  ⟨96, ![13, 13, 33, 73, 76], ![81, 81, 201, 441, 459], 3272493/10^8, 211410713/10^8⟩
theorem cell4653_ok : cell4653.linearCheck = true ∨ cell4653.check = true :=
  Or.inl (by decide +kernel)

def cell4654 : QuadraticCell :=
  ⟨96, ![13, 13, 33, 73, 77], ![81, 81, 201, 441, 465], 3272493/10^8, 217897920/10^8⟩
theorem cell4654_ok : cell4654.linearCheck = true ∨ cell4654.check = true :=
  Or.inl (by decide +kernel)

def cell4655 : QuadraticCell :=
  ⟨96, ![13, 13, 33, 74, 74], ![81, 81, 201, 447, 447], 3272493/10^8, 204871137/10^8⟩
theorem cell4655_ok : cell4655.linearCheck = true ∨ cell4655.check = true :=
  Or.inl (by decide +kernel)

def cell4656 : QuadraticCell :=
  ⟨96, ![13, 13, 33, 74, 75], ![81, 81, 201, 447, 453], 3272493/10^8, 211414797/10^8⟩
theorem cell4656_ok : cell4656.linearCheck = true ∨ cell4656.check = true :=
  Or.inl (by decide +kernel)

def cell4657 : QuadraticCell :=
  ⟨96, ![13, 13, 33, 74, 76], ![81, 81, 201, 447, 459], 3272493/10^8, 217942056/10^8⟩
theorem cell4657_ok : cell4657.linearCheck = true ∨ cell4657.check = true :=
  Or.inl (by decide +kernel)

def cell4658 : QuadraticCell :=
  ⟨96, ![13, 13, 33, 74, 77], ![81, 81, 201, 447, 465], 3272493/10^8, 224427607/10^8⟩
theorem cell4658_ok : cell4658.linearCheck = true ∨ cell4658.check = true :=
  Or.inl (by decide +kernel)

def cell4659 : QuadraticCell :=
  ⟨96, ![13, 13, 33, 75, 75], ![81, 81, 201, 453, 453], 3272493/10^8, 217958467/10^8⟩
theorem cell4659_ok : cell4659.linearCheck = true ∨ cell4659.check = true :=
  Or.inl (by decide +kernel)

def cell4660 : QuadraticCell :=
  ⟨96, ![13, 13, 33, 75, 76], ![81, 81, 201, 453, 459], 3272493/10^8, 224485804/10^8⟩
theorem cell4660_ok : cell4660.linearCheck = true ∨ cell4660.check = true :=
  Or.inl (by decide +kernel)

def cell4661 : QuadraticCell :=
  ⟨96, ![13, 13, 33, 78, 79], ![81, 81, 201, 471, 477], 3272493/10^8, 263200884/10^8⟩
theorem cell4661_ok : cell4661.linearCheck = true ∨ cell4661.check = true :=
  Or.inl (by decide +kernel)

def cell4662 : QuadraticCell :=
  ⟨96, ![13, 13, 33, 79, 79], ![81, 81, 201, 477, 477], 3272493/10^8, 269559529/10^8⟩
theorem cell4662_ok : cell4662.linearCheck = true ∨ cell4662.check = true :=
  Or.inl (by decide +kernel)

def cell4663 : QuadraticCell :=
  ⟨96, ![13, 13, 34, 74, 76], ![81, 81, 207, 447, 459], 3272493/10^8, 212106667/10^8⟩
theorem cell4663_ok : cell4663.linearCheck = true ∨ cell4663.check = true :=
  Or.inl (by decide +kernel)

def cell4664 : QuadraticCell :=
  ⟨96, ![13, 13, 34, 74, 77], ![81, 81, 207, 447, 465], 3272493/10^8, 218579851/10^8⟩
theorem cell4664_ok : cell4664.linearCheck = true ∨ cell4664.check = true :=
  Or.inl (by decide +kernel)

def cell4665 : QuadraticCell :=
  ⟨96, ![13, 13, 34, 75, 76], ![81, 81, 207, 453, 459], 3272493/10^8, 218649408/10^8⟩
theorem cell4665_ok : cell4665.linearCheck = true ∨ cell4665.check = true :=
  Or.inl (by decide +kernel)

def cell4666 : QuadraticCell :=
  ⟨96, ![13, 13, 34, 75, 77], ![81, 81, 207, 453, 465], 3272493/10^8, 225123049/10^8⟩
theorem cell4666_ok : cell4666.linearCheck = true ∨ cell4666.check = true :=
  Or.inl (by decide +kernel)

def cell4667 : QuadraticCell :=
  ⟨96, ![13, 13, 34, 76, 76], ![81, 81, 207, 459, 459], 3272493/10^8, 225171192/10^8⟩
theorem cell4667_ok : cell4667.linearCheck = true ∨ cell4667.check = true :=
  Or.inl (by decide +kernel)

def cell4668 : QuadraticCell :=
  ⟨96, ![13, 13, 34, 79, 79], ![81, 81, 207, 477, 477], 3272493/10^8, 263630921/10^8⟩
theorem cell4668_ok : cell4668.linearCheck = true ∨ cell4668.check = true :=
  Or.inl (by decide +kernel)

def cell4669 : QuadraticCell :=
  ⟨96, ![13, 13, 35, 74, 76], ![81, 81, 213, 447, 459], 3272493/10^8, 206528313/10^8⟩
theorem cell4669_ok : cell4669.linearCheck = true ∨ cell4669.check = true :=
  Or.inl (by decide +kernel)

def cell4670 : QuadraticCell :=
  ⟨96, ![13, 13, 35, 74, 77], ![81, 81, 213, 447, 465], 3272493/10^8, 212985289/10^8⟩
theorem cell4670_ok : cell4670.linearCheck = true ∨ cell4670.check = true :=
  Or.inl (by decide +kernel)

def cell4671 : QuadraticCell :=
  ⟨96, ![13, 13, 35, 75, 76], ![81, 81, 213, 453, 459], 3272493/10^8, 213068301/10^8⟩
theorem cell4671_ok : cell4671.linearCheck = true ∨ cell4671.check = true :=
  Or.inl (by decide +kernel)

def cell4672 : QuadraticCell :=
  ⟨96, ![13, 13, 35, 75, 77], ![81, 81, 213, 453, 465], 3272493/10^8, 219526309/10^8⟩
theorem cell4672_ok : cell4672.linearCheck = true ∨ cell4672.check = true :=
  Or.inl (by decide +kernel)

def cell4673 : QuadraticCell :=
  ⟨96, ![13, 13, 35, 76, 76], ![81, 81, 213, 459, 459], 3272493/10^8, 219580946/10^8⟩
theorem cell4673_ok : cell4673.linearCheck = true ∨ cell4673.check = true :=
  Or.inl (by decide +kernel)

def cell4674 : QuadraticCell :=
  ⟨96, ![13, 13, 35, 76, 77], ![81, 81, 213, 459, 465], 3272493/10^8, 226041924/10^8⟩
theorem cell4674_ok : cell4674.linearCheck = true ∨ cell4674.check = true :=
  Or.inl (by decide +kernel)

def cell4675 : QuadraticCell :=
  ⟨96, ![13, 13, 36, 76, 76], ![81, 81, 219, 459, 459], 3272493/10^8, 214287955/10^8⟩
theorem cell4675_ok : cell4675.linearCheck = true ∨ cell4675.check = true :=
  Or.inl (by decide +kernel)

def cell4676 : QuadraticCell :=
  ⟨96, ![13, 13, 36, 76, 77], ![81, 81, 219, 459, 465], 3272493/10^8, 220729871/10^8⟩
theorem cell4676_ok : cell4676.linearCheck = true ∨ cell4676.check = true :=
  Or.inl (by decide +kernel)

def cell4677 : QuadraticCell :=
  ⟨96, ![13, 13, 36, 77, 77], ![81, 81, 219, 465, 465], 3272493/10^8, 227177612/10^8⟩
theorem cell4677_ok : cell4677.linearCheck = true ∨ cell4677.check = true :=
  Or.inl (by decide +kernel)

def cell4678 : QuadraticCell :=
  ⟨96, ![13, 13, 37, 76, 76], ![81, 81, 225, 459, 459], 3272493/10^8, 209338258/10^8⟩
theorem cell4678_ok : cell4678.linearCheck = true ∨ cell4678.check = true :=
  Or.inl (by decide +kernel)

def cell4679 : QuadraticCell :=
  ⟨96, ![13, 13, 37, 76, 77], ![81, 81, 225, 459, 465], 3272493/10^8, 215756079/10^8⟩
theorem cell4679_ok : cell4679.linearCheck = true ∨ cell4679.check = true :=
  Or.inl (by decide +kernel)

def cell4680 : QuadraticCell :=
  ⟨96, ![13, 13, 37, 77, 77], ![81, 81, 225, 465, 465], 3272493/10^8, 222181251/10^8⟩
theorem cell4680_ok : cell4680.linearCheck = true ∨ cell4680.check = true :=
  Or.inl (by decide +kernel)

def cell4681 : QuadraticCell :=
  ⟨96, ![13, 14, 33, 76, 76], ![81, 87, 201, 459, 459], 3272493/10^8, 226740226/10^8⟩
theorem cell4681_ok : cell4681.linearCheck = true ∨ cell4681.check = true :=
  Or.inl (by decide +kernel)

def cell4682 : QuadraticCell :=
  ⟨96, ![13, 14, 34, 76, 76], ![81, 87, 207, 459, 459], 3272493/10^8, 220834462/10^8⟩
theorem cell4682_ok : cell4682.linearCheck = true ∨ cell4682.check = true :=
  Or.inl (by decide +kernel)

def cell4683 : QuadraticCell :=
  ⟨96, ![13, 14, 34, 76, 77], ![81, 87, 207, 459, 465], 3272493/10^8, 227329193/10^8⟩
theorem cell4683_ok : cell4683.linearCheck = true ∨ cell4683.check = true :=
  Or.inl (by decide +kernel)

def cell4684 : QuadraticCell :=
  ⟨96, ![13, 14, 35, 76, 76], ![81, 87, 213, 459, 459], 3272493/10^8, 215170383/10^8⟩
theorem cell4684_ok : cell4684.linearCheck = true ∨ cell4684.check = true :=
  Or.inl (by decide +kernel)

def cell4685 : QuadraticCell :=
  ⟨96, ![13, 14, 35, 76, 77], ![81, 87, 213, 459, 465], 3272493/10^8, 221652594/10^8⟩
theorem cell4685_ok : cell4685.linearCheck = true ∨ cell4685.check = true :=
  Or.inl (by decide +kernel)

def cell4686 : QuadraticCell :=
  ⟨96, ![13, 14, 35, 77, 77], ![81, 87, 213, 465, 465], 3272493/10^8, 228138322/10^8⟩
theorem cell4686_ok : cell4686.linearCheck = true ∨ cell4686.check = true :=
  Or.inl (by decide +kernel)

def cell4687 : QuadraticCell :=
  ⟨96, ![13, 14, 36, 76, 78], ![81, 87, 219, 459, 471], 3272493/10^8, 222652485/10^8⟩
theorem cell4687_ok : cell4687.linearCheck = true ∨ cell4687.check = true :=
  Or.inl (by decide +kernel)

def cell4688 : QuadraticCell :=
  ⟨96, ![13, 14, 36, 76, 79], ![81, 87, 219, 459, 477], 3272493/10^8, 228954255/10^8⟩
theorem cell4688_ok : cell4688.linearCheck = true ∨ cell4688.check = true :=
  Or.inr (by decide +kernel)

def cell4689 : QuadraticCell :=
  ⟨96, ![13, 14, 36, 77, 78], ![81, 87, 219, 465, 471], 3272493/10^8, 229128784/10^8⟩
theorem cell4689_ok : cell4689.linearCheck = true ∨ cell4689.check = true :=
  Or.inr (by decide +kernel)

def cell4690 : QuadraticCell :=
  ⟨96, ![13, 14, 37, 76, 78], ![81, 87, 225, 459, 471], 3272493/10^8, 217559025/10^8⟩
theorem cell4690_ok : cell4690.linearCheck = true ∨ cell4690.check = true :=
  Or.inl (by decide +kernel)

def cell4691 : QuadraticCell :=
  ⟨96, ![13, 14, 37, 76, 79], ![81, 87, 225, 459, 477], 3272493/10^8, 223827450/10^8⟩
theorem cell4691_ok : cell4691.linearCheck = true ∨ cell4691.check = true :=
  Or.inl (by decide +kernel)

def cell4692 : QuadraticCell :=
  ⟨96, ![13, 14, 37, 77, 78], ![81, 87, 225, 465, 471], 3272493/10^8, 224017032/10^8⟩
theorem cell4692_ok : cell4692.linearCheck = true ∨ cell4692.check = true :=
  Or.inl (by decide +kernel)

def cell4693 : QuadraticCell :=
  ⟨96, ![13, 14, 37, 77, 79], ![81, 87, 225, 465, 477], 3272493/10^8, 230294028/10^8⟩
theorem cell4693_ok : cell4693.linearCheck = true ∨ cell4693.check = true :=
  Or.inr (by decide +kernel)

def cell4694 : QuadraticCell :=
  ⟨96, ![13, 15, 32, 76, 76], ![81, 93, 195, 459, 459], 3272493/10^8, 228405425/10^8⟩
theorem cell4694_ok : cell4694.linearCheck = true ∨ cell4694.check = true :=
  Or.inl (by decide +kernel)

def cell4695 : QuadraticCell :=
  ⟨96, ![13, 15, 33, 76, 76], ![81, 93, 201, 459, 459], 3272493/10^8, 222252459/10^8⟩
theorem cell4695_ok : cell4695.linearCheck = true ∨ cell4695.check = true :=
  Or.inl (by decide +kernel)

def cell4696 : QuadraticCell :=
  ⟨96, ![13, 15, 33, 76, 77], ![81, 93, 201, 459, 465], 3272493/10^8, 228770234/10^8⟩
theorem cell4696_ok : cell4696.linearCheck = true ∨ cell4696.check = true :=
  Or.inr (by decide +kernel)

def cell4697 : QuadraticCell :=
  ⟨96, ![13, 15, 34, 76, 76], ![81, 93, 207, 459, 459], 3272493/10^8, 216287804/10^8⟩
theorem cell4697_ok : cell4697.linearCheck = true ∨ cell4697.check = true :=
  Or.inl (by decide +kernel)

def cell4698 : QuadraticCell :=
  ⟨96, ![13, 15, 34, 76, 77], ![81, 93, 207, 459, 465], 3272493/10^8, 222798071/10^8⟩
theorem cell4698_ok : cell4698.linearCheck = true ∨ cell4698.check = true :=
  Or.inl (by decide +kernel)

def cell4699 : QuadraticCell :=
  ⟨96, ![13, 15, 34, 77, 77], ![81, 93, 207, 465, 465], 3272493/10^8, 229310248/10^8⟩
theorem cell4699_ok : cell4699.linearCheck = true ∨ cell4699.check = true :=
  Or.inr (by decide +kernel)

def cell4700 : QuadraticCell :=
  ⟨96, ![13, 15, 35, 76, 76], ![81, 93, 213, 459, 459], 3272493/10^8, 210554065/10^8⟩
theorem cell4700_ok : cell4700.linearCheck = true ∨ cell4700.check = true :=
  Or.inl (by decide +kernel)

def cell4701 : QuadraticCell :=
  ⟨96, ![13, 15, 35, 76, 77], ![81, 93, 213, 459, 465], 3272493/10^8, 217054041/10^8⟩
theorem cell4701_ok : cell4701.linearCheck = true ∨ cell4701.check = true :=
  Or.inl (by decide +kernel)

def cell4702 : QuadraticCell :=
  ⟨96, ![13, 15, 35, 77, 77], ![81, 93, 213, 465, 465], 3272493/10^8, 223556575/10^8⟩
theorem cell4702_ok : cell4702.linearCheck = true ∨ cell4702.check = true :=
  Or.inl (by decide +kernel)

def cell4703 : QuadraticCell :=
  ⟨96, ![13, 15, 36, 76, 78], ![81, 93, 219, 459, 471], 3272493/10^8, 218004222/10^8⟩
theorem cell4703_ok : cell4703.linearCheck = true ∨ cell4703.check = true :=
  Or.inl (by decide +kernel)

def cell4704 : QuadraticCell :=
  ⟨96, ![13, 15, 36, 76, 79], ![81, 93, 219, 459, 477], 3272493/10^8, 224341127/10^8⟩
theorem cell4704_ok : cell4704.linearCheck = true ∨ cell4704.check = true :=
  Or.inl (by decide +kernel)

def cell4705 : QuadraticCell :=
  ⟨96, ![13, 15, 36, 77, 78], ![81, 93, 219, 465, 471], 3272493/10^8, 224498497/10^8⟩
theorem cell4705_ok : cell4705.linearCheck = true ∨ cell4705.check = true :=
  Or.inl (by decide +kernel)

def cell4706 : QuadraticCell :=
  ⟨96, ![13, 15, 36, 77, 79], ![81, 93, 219, 465, 477], 3272493/10^8, 230841041/10^8⟩
theorem cell4706_ok : cell4706.linearCheck = true ∨ cell4706.check = true :=
  Or.inr (by decide +kernel)

def cell4707 : QuadraticCell :=
  ⟨96, ![13, 15, 37, 76, 78], ![81, 93, 225, 459, 471], 3272493/10^8, 212825797/10^8⟩
theorem cell4707_ok : cell4707.linearCheck = true ∨ cell4707.check = true :=
  Or.inl (by decide +kernel)

def cell4708 : QuadraticCell :=
  ⟨96, ![13, 15, 37, 76, 79], ![81, 93, 225, 459, 477], 3272493/10^8, 219131916/10^8⟩
theorem cell4708_ok : cell4708.linearCheck = true ∨ cell4708.check = true :=
  Or.inl (by decide +kernel)

def cell4709 : QuadraticCell :=
  ⟨96, ![13, 15, 37, 77, 78], ![81, 93, 225, 465, 471], 3272493/10^8, 219304320/10^8⟩
theorem cell4709_ok : cell4709.linearCheck = true ∨ cell4709.check = true :=
  Or.inl (by decide +kernel)

def cell4710 : QuadraticCell :=
  ⟨96, ![13, 15, 37, 77, 79], ![81, 93, 225, 465, 477], 3272493/10^8, 225617535/10^8⟩
theorem cell4710_ok : cell4710.linearCheck = true ∨ cell4710.check = true :=
  Or.inl (by decide +kernel)

def cell4711 : QuadraticCell :=
  ⟨96, ![14, 14, 32, 76, 76], ![87, 87, 195, 459, 459], 3272493/10^8, 228732439/10^8⟩
theorem cell4711_ok : cell4711.linearCheck = true ∨ cell4711.check = true :=
  Or.inr (by decide +kernel)

def cell4712 : QuadraticCell :=
  ⟨96, ![14, 14, 33, 76, 76], ![87, 87, 201, 459, 459], 3272493/10^8, 222576729/10^8⟩
theorem cell4712_ok : cell4712.linearCheck = true ∨ cell4712.check = true :=
  Or.inl (by decide +kernel)

def cell4713 : QuadraticCell :=
  ⟨96, ![14, 14, 33, 76, 77], ![87, 87, 201, 459, 465], 3272493/10^8, 229095221/10^8⟩
theorem cell4713_ok : cell4713.linearCheck = true ∨ cell4713.check = true :=
  Or.inr (by decide +kernel)

def cell4714 : QuadraticCell :=
  ⟨96, ![14, 14, 34, 76, 76], ![87, 87, 207, 459, 459], 3272493/10^8, 216608624/10^8⟩
theorem cell4714_ok : cell4714.linearCheck = true ∨ cell4714.check = true :=
  Or.inl (by decide +kernel)

def cell4715 : QuadraticCell :=
  ⟨96, ![14, 14, 34, 76, 77], ![87, 87, 207, 459, 465], 3272493/10^8, 223119739/10^8⟩
theorem cell4715_ok : cell4715.linearCheck = true ∨ cell4715.check = true :=
  Or.inl (by decide +kernel)

def cell4716 : QuadraticCell :=
  ⟨96, ![14, 14, 34, 77, 77], ![87, 87, 207, 465, 465], 3272493/10^8, 229632713/10^8⟩
theorem cell4716_ok : cell4716.linearCheck = true ∨ cell4716.check = true :=
  Or.inr (by decide +kernel)

def cell4717 : QuadraticCell :=
  ⟨96, ![14, 14, 35, 76, 76], ![87, 87, 213, 459, 459], 3272493/10^8, 210870668/10^8⟩
theorem cell4717_ok : cell4717.linearCheck = true ∨ cell4717.check = true :=
  Or.inl (by decide +kernel)

def cell4718 : QuadraticCell :=
  ⟨96, ![14, 14, 35, 76, 77], ![87, 87, 213, 459, 465], 3272493/10^8, 217371655/10^8⟩
theorem cell4718_ok : cell4718.linearCheck = true ∨ cell4718.check = true :=
  Or.inl (by decide +kernel)

def cell4719 : QuadraticCell :=
  ⟨96, ![14, 14, 35, 77, 77], ![87, 87, 213, 465, 465], 3272493/10^8, 223875138/10^8⟩
theorem cell4719_ok : cell4719.linearCheck = true ∨ cell4719.check = true :=
  Or.inl (by decide +kernel)

def cell4720 : QuadraticCell :=
  ⟨96, ![14, 14, 37, 78, 78], ![87, 87, 225, 471, 471], 3272493/10^8, 226027423/10^8⟩
theorem cell4720_ok : cell4720.linearCheck = true ∨ cell4720.check = true :=
  Or.inl (by decide +kernel)

def cell4721 : QuadraticCell :=
  ⟨96, ![14, 14, 38, 78, 78], ![87, 87, 231, 471, 471], 3272493/10^8, 221154787/10^8⟩
theorem cell4721_ok : cell4721.linearCheck = true ∨ cell4721.check = true :=
  Or.inl (by decide +kernel)

def cell4722 : QuadraticCell :=
  ⟨96, ![14, 14, 38, 78, 79], ![87, 87, 231, 471, 477], 3272493/10^8, 227446518/10^8⟩
theorem cell4722_ok : cell4722.linearCheck = true ∨ cell4722.check = true :=
  Or.inl (by decide +kernel)

def cell4723 : QuadraticCell :=
  ⟨96, ![14, 14, 39, 78, 78], ![87, 87, 237, 471, 471], 3272493/10^8, 216675879/10^8⟩
theorem cell4723_ok : cell4723.linearCheck = true ∨ cell4723.check = true :=
  Or.inl (by decide +kernel)

def cell4724 : QuadraticCell :=
  ⟨96, ![14, 14, 39, 78, 79], ![87, 87, 237, 471, 477], 3272493/10^8, 222927669/10^8⟩
theorem cell4724_ok : cell4724.linearCheck = true ∨ cell4724.check = true :=
  Or.inl (by decide +kernel)

def cell4725 : QuadraticCell :=
  ⟨96, ![14, 14, 39, 79, 79], ![87, 87, 237, 477, 477], 3272493/10^8, 229195764/10^8⟩
theorem cell4725_ok : cell4725.linearCheck = true ∨ cell4725.check = true :=
  Or.inr (by decide +kernel)

def cell4726 : QuadraticCell :=
  ⟨96, ![14, 15, 32, 76, 76], ![87, 93, 195, 459, 459], 3272493/10^8, 224401960/10^8⟩
theorem cell4726_ok : cell4726.linearCheck = true ∨ cell4726.check = true :=
  Or.inl (by decide +kernel)

def cell4727 : QuadraticCell :=
  ⟨96, ![14, 15, 33, 76, 76], ![87, 93, 201, 459, 459], 3272493/10^8, 218199188/10^8⟩
theorem cell4727_ok : cell4727.linearCheck = true ∨ cell4727.check = true :=
  Or.inl (by decide +kernel)

def cell4728 : QuadraticCell :=
  ⟨96, ![14, 15, 33, 76, 77], ![87, 93, 201, 459, 465], 3272493/10^8, 224728657/10^8⟩
theorem cell4728_ok : cell4728.linearCheck = true ∨ cell4728.check = true :=
  Or.inl (by decide +kernel)

def cell4729 : QuadraticCell :=
  ⟨96, ![14, 15, 34, 76, 76], ![87, 93, 207, 459, 459], 3272493/10^8, 212172832/10^8⟩
theorem cell4729_ok : cell4729.linearCheck = true ∨ cell4729.check = true :=
  Or.inl (by decide +kernel)

def cell4730 : QuadraticCell :=
  ⟨96, ![14, 15, 34, 76, 77], ![87, 93, 207, 459, 465], 3272493/10^8, 218696813/10^8⟩
theorem cell4730_ok : cell4730.linearCheck = true ∨ cell4730.check = true :=
  Or.inl (by decide +kernel)

def cell4731 : QuadraticCell :=
  ⟨96, ![14, 15, 34, 77, 77], ![87, 93, 207, 465, 465], 3272493/10^8, 225221945/10^8⟩
theorem cell4731_ok : cell4731.linearCheck = true ∨ cell4731.check = true :=
  Or.inl (by decide +kernel)

def cell4732 : QuadraticCell :=
  ⟨96, ![14, 15, 35, 76, 76], ![87, 93, 213, 459, 459], 3272493/10^8, 206365256/10^8⟩
theorem cell4732_ok : cell4732.linearCheck = true ∨ cell4732.check = true :=
  Or.inl (by decide +kernel)

def cell4733 : QuadraticCell :=
  ⟨96, ![14, 15, 35, 76, 77], ![87, 93, 213, 459, 465], 3272493/10^8, 212881377/10^8⟩
theorem cell4733_ok : cell4733.linearCheck = true ∨ cell4733.check = true :=
  Or.inl (by decide +kernel)

def cell4734 : QuadraticCell :=
  ⟨96, ![14, 15, 35, 77, 77], ![87, 93, 213, 465, 465], 3272493/10^8, 219399146/10^8⟩
theorem cell4734_ok : cell4734.linearCheck = true ∨ cell4734.check = true :=
  Or.inl (by decide +kernel)

def cell4735 : QuadraticCell :=
  ⟨96, ![14, 15, 36, 78, 78], ![87, 93, 219, 471, 471], 3272493/10^8, 226745296/10^8⟩
theorem cell4735_ok : cell4735.linearCheck = true ∨ cell4735.check = true :=
  Or.inl (by decide +kernel)

def cell4736 : QuadraticCell :=
  ⟨96, ![14, 15, 37, 78, 78], ![87, 93, 225, 471, 471], 3272493/10^8, 221443061/10^8⟩
theorem cell4736_ok : cell4736.linearCheck = true ∨ cell4736.check = true :=
  Or.inl (by decide +kernel)

def cell4737 : QuadraticCell :=
  ⟨96, ![14, 15, 37, 78, 79], ![87, 93, 225, 471, 477], 3272493/10^8, 227801443/10^8⟩
theorem cell4737_ok : cell4737.linearCheck = true ∨ cell4737.check = true :=
  Or.inl (by decide +kernel)

def cell4738 : QuadraticCell :=
  ⟨96, ![14, 15, 38, 78, 78], ![87, 93, 231, 471, 471], 3272493/10^8, 216480195/10^8⟩
theorem cell4738_ok : cell4738.linearCheck = true ∨ cell4738.check = true :=
  Or.inl (by decide +kernel)

def cell4739 : QuadraticCell :=
  ⟨96, ![14, 15, 38, 78, 79], ![87, 93, 231, 471, 477], 3272493/10^8, 222807835/10^8⟩
theorem cell4739_ok : cell4739.linearCheck = true ∨ cell4739.check = true :=
  Or.inl (by decide +kernel)

def cell4740 : QuadraticCell :=
  ⟨96, ![14, 15, 38, 79, 79], ![87, 93, 231, 477, 477], 3272493/10^8, 229147619/10^8⟩
theorem cell4740_ok : cell4740.linearCheck = true ∨ cell4740.check = true :=
  Or.inr (by decide +kernel)

def cell4741 : QuadraticCell :=
  ⟨96, ![14, 15, 39, 78, 78], ![87, 93, 237, 471, 471], 3272493/10^8, 211902504/10^8⟩
theorem cell4741_ok : cell4741.linearCheck = true ∨ cell4741.check = true :=
  Or.inl (by decide +kernel)

def cell4742 : QuadraticCell :=
  ⟨96, ![14, 15, 39, 78, 79], ![87, 93, 237, 471, 477], 3272493/10^8, 218192939/10^8⟩
theorem cell4742_ok : cell4742.linearCheck = true ∨ cell4742.check = true :=
  Or.inl (by decide +kernel)

def cell4743 : QuadraticCell :=
  ⟨96, ![14, 15, 39, 79, 79], ![87, 93, 237, 477, 477], 3272493/10^8, 224497861/10^8⟩
theorem cell4743_ok : cell4743.linearCheck = true ∨ cell4743.check = true :=
  Or.inl (by decide +kernel)

def cell4744 : QuadraticCell :=
  ⟨96, ![15, 15, 32, 76, 76], ![93, 93, 195, 459, 459], 3272493/10^8, 220180820/10^8⟩
theorem cell4744_ok : cell4744.linearCheck = true ∨ cell4744.check = true :=
  Or.inl (by decide +kernel)

def cell4745 : QuadraticCell :=
  ⟨96, ![15, 15, 32, 76, 77], ![93, 93, 195, 459, 465], 3272493/10^8, 226720678/10^8⟩
theorem cell4745_ok : cell4745.linearCheck = true ∨ cell4745.check = true :=
  Or.inl (by decide +kernel)

def cell4746 : QuadraticCell :=
  ⟨96, ![15, 15, 33, 76, 76], ![93, 93, 201, 459, 459], 3272493/10^8, 213932265/10^8⟩
theorem cell4746_ok : cell4746.linearCheck = true ∨ cell4746.check = true :=
  Or.inl (by decide +kernel)

def cell4747 : QuadraticCell :=
  ⟨96, ![15, 15, 33, 76, 77], ![93, 93, 201, 459, 465], 3272493/10^8, 220469865/10^8⟩
theorem cell4747_ok : cell4747.linearCheck = true ∨ cell4747.check = true :=
  Or.inl (by decide +kernel)

def cell4748 : QuadraticCell :=
  ⟨96, ![15, 15, 33, 77, 77], ![93, 93, 201, 465, 465], 3272493/10^8, 227007824/10^8⟩
theorem cell4748_ok : cell4748.linearCheck = true ∨ cell4748.check = true :=
  Or.inl (by decide +kernel)

def cell4749 : QuadraticCell :=
  ⟨96, ![15, 15, 34, 76, 76], ![93, 93, 207, 459, 459], 3272493/10^8, 207848425/10^8⟩
theorem cell4749_ok : cell4749.linearCheck = true ∨ cell4749.check = true :=
  Or.inl (by decide +kernel)

def cell4750 : QuadraticCell :=
  ⟨96, ![15, 15, 34, 76, 77], ![93, 93, 207, 459, 465], 3272493/10^8, 214382409/10^8⟩
theorem cell4750_ok : cell4750.linearCheck = true ∨ cell4750.check = true :=
  Or.inl (by decide +kernel)

def cell4751 : QuadraticCell :=
  ⟨96, ![15, 15, 34, 77, 77], ![93, 93, 207, 465, 465], 3272493/10^8, 220916975/10^8⟩
theorem cell4751_ok : cell4751.linearCheck = true ∨ cell4751.check = true :=
  Or.inl (by decide +kernel)

def cell4752 : QuadraticCell :=
  ⟨96, ![15, 15, 35, 76, 76], ![93, 93, 213, 459, 459], 3272493/10^8, 201971390/10^8⟩
theorem cell4752_ok : cell4752.linearCheck = true ∨ cell4752.check = true :=
  Or.inl (by decide +kernel)

def cell4753 : QuadraticCell :=
  ⟨96, ![15, 15, 35, 76, 77], ![93, 93, 213, 459, 465], 3272493/10^8, 208499803/10^8⟩
theorem cell4753_ok : cell4753.linearCheck = true ∨ cell4753.check = true :=
  Or.inl (by decide +kernel)

def cell4754 : QuadraticCell :=
  ⟨96, ![15, 15, 35, 77, 77], ![93, 93, 213, 465, 465], 3272493/10^8, 215029152/10^8⟩
theorem cell4754_ok : cell4754.linearCheck = true ∨ cell4754.check = true :=
  Or.inl (by decide +kernel)

def cell4755 : QuadraticCell :=
  ⟨96, ![15, 15, 35, 78, 78], ![93, 93, 213, 471, 471], 3272493/10^8, 228011156/10^8⟩
theorem cell4755_ok : cell4755.linearCheck = true ∨ cell4755.check = true :=
  Or.inl (by decide +kernel)

def cell4756 : QuadraticCell :=
  ⟨96, ![15, 15, 36, 78, 78], ![93, 93, 219, 471, 471], 3272493/10^8, 222343264/10^8⟩
theorem cell4756_ok : cell4756.linearCheck = true ∨ cell4756.check = true :=
  Or.inl (by decide +kernel)

def cell4757 : QuadraticCell :=
  ⟨96, ![15, 15, 36, 78, 79], ![93, 93, 219, 471, 477], 3272493/10^8, 228755977/10^8⟩
theorem cell4757_ok : cell4757.linearCheck = true ∨ cell4757.check = true :=
  Or.inr (by decide +kernel)

def cell4758 : QuadraticCell :=
  ⟨96, ![15, 15, 37, 78, 78], ![93, 93, 225, 471, 471], 3272493/10^8, 216959226/10^8⟩
theorem cell4758_ok : cell4758.linearCheck = true ∨ cell4758.check = true :=
  Or.inl (by decide +kernel)

def cell4759 : QuadraticCell :=
  ⟨96, ![15, 15, 37, 78, 79], ![93, 93, 225, 471, 477], 3272493/10^8, 223349395/10^8⟩
theorem cell4759_ok : cell4759.linearCheck = true ∨ cell4759.check = true :=
  Or.inl (by decide +kernel)

def cell4760 : QuadraticCell :=
  ⟨96, ![15, 15, 37, 79, 79], ![93, 93, 225, 477, 477], 3272493/10^8, 229748213/10^8⟩
theorem cell4760_ok : cell4760.linearCheck = true ∨ cell4760.check = true :=
  Or.inr (by decide +kernel)

def cell4761 : QuadraticCell :=
  ⟨96, ![15, 15, 38, 78, 78], ![93, 93, 231, 471, 471], 3272493/10^8, 211904583/10^8⟩
theorem cell4761_ok : cell4761.linearCheck = true ∨ cell4761.check = true :=
  Or.inl (by decide +kernel)

def cell4762 : QuadraticCell :=
  ⟨96, ![15, 15, 38, 78, 79], ![93, 93, 231, 471, 477], 3272493/10^8, 218266781/10^8⟩
theorem cell4762_ok : cell4762.linearCheck = true ∨ cell4762.check = true :=
  Or.inl (by decide +kernel)

def cell4763 : QuadraticCell :=
  ⟨96, ![15, 15, 38, 79, 79], ![93, 93, 231, 477, 477], 3272493/10^8, 224639413/10^8⟩
theorem cell4763_ok : cell4763.linearCheck = true ∨ cell4763.check = true :=
  Or.inl (by decide +kernel)

def cell4764 : QuadraticCell :=
  ⟨96, ![15, 15, 39, 78, 78], ![93, 93, 237, 471, 471], 3272493/10^8, 207225840/10^8⟩
theorem cell4764_ok : cell4764.linearCheck = true ∨ cell4764.check = true :=
  Or.inl (by decide +kernel)

def cell4765 : QuadraticCell :=
  ⟨96, ![15, 15, 39, 78, 79], ![93, 93, 237, 471, 477], 3272493/10^8, 213553775/10^8⟩
theorem cell4765_ok : cell4765.linearCheck = true ∨ cell4765.check = true :=
  Or.inl (by decide +kernel)

def cell4766 : QuadraticCell :=
  ⟨96, ![15, 15, 39, 79, 79], ![93, 93, 237, 477, 477], 3272493/10^8, 219894348/10^8⟩
theorem cell4766_ok : cell4766.linearCheck = true ∨ cell4766.check = true :=
  Or.inl (by decide +kernel)

def cell4767 : QuadraticCell :=
  ⟨96, ![16, 16, 24, 48, 48], ![99, 99, 147, 291, 291], 3272493/10^8, 269933178/10^8⟩
theorem cell4767_ok : cell4767.linearCheck = true ∨ cell4767.check = true :=
  Or.inl (by decide +kernel)

def cell4768 : QuadraticCell :=
  ⟨96, ![16, 16, 24, 48, 49], ![99, 99, 147, 291, 297], 3272493/10^8, 263392909/10^8⟩
theorem cell4768_ok : cell4768.linearCheck = true ∨ cell4768.check = true :=
  Or.inl (by decide +kernel)

def cell4769 : QuadraticCell :=
  ⟨96, ![16, 16, 24, 49, 49], ![99, 99, 147, 297, 297], 3272493/10^8, 256852820/10^8⟩
theorem cell4769_ok : cell4769.linearCheck = true ∨ cell4769.check = true :=
  Or.inr (by decide +kernel)

def cell4770 : QuadraticCell :=
  ⟨96, ![16, 16, 25, 48, 48], ![99, 99, 153, 291, 291], 3272493/10^8, 269799654/10^8⟩
theorem cell4770_ok : cell4770.linearCheck = true ∨ cell4770.check = true :=
  Or.inl (by decide +kernel)

def cell4771 : QuadraticCell :=
  ⟨96, ![16, 16, 25, 48, 49], ![99, 99, 153, 291, 297], 3272493/10^8, 263256067/10^8⟩
theorem cell4771_ok : cell4771.linearCheck = true ∨ cell4771.check = true :=
  Or.inl (by decide +kernel)

def cell4772 : QuadraticCell :=
  ⟨96, ![16, 16, 25, 49, 49], ![99, 99, 153, 297, 297], 3272493/10^8, 256712492/10^8⟩
theorem cell4772_ok : cell4772.linearCheck = true ∨ cell4772.check = true :=
  Or.inr (by decide +kernel)

def cell4773 : QuadraticCell :=
  ⟨96, ![16, 16, 26, 48, 48], ![99, 99, 159, 291, 291], 3272493/10^8, 269396655/10^8⟩
theorem cell4773_ok : cell4773.linearCheck = true ∨ cell4773.check = true :=
  Or.inl (by decide +kernel)

def cell4774 : QuadraticCell :=
  ⟨96, ![16, 16, 26, 48, 49], ![99, 99, 159, 291, 297], 3272493/10^8, 262853691/10^8⟩
theorem cell4774_ok : cell4774.linearCheck = true ∨ cell4774.check = true :=
  Or.inl (by decide +kernel)

def cell4775 : QuadraticCell :=
  ⟨96, ![16, 16, 27, 48, 48], ![99, 99, 165, 291, 291], 3272493/10^8, 268724703/10^8⟩
theorem cell4775_ok : cell4775.linearCheck = true ∨ cell4775.check = true :=
  Or.inl (by decide +kernel)

def cell4776 : QuadraticCell :=
  ⟨96, ![16, 16, 27, 48, 49], ![99, 99, 165, 291, 297], 3272493/10^8, 262186288/10^8⟩
theorem cell4776_ok : cell4776.linearCheck = true ∨ cell4776.check = true :=
  Or.inl (by decide +kernel)

def cell4777 : QuadraticCell :=
  ⟨96, ![16, 16, 28, 48, 48], ![99, 99, 171, 291, 291], 3272493/10^8, 267784663/10^8⟩
theorem cell4777_ok : cell4777.linearCheck = true ∨ cell4777.check = true :=
  Or.inl (by decide +kernel)

def cell4778 : QuadraticCell :=
  ⟨96, ![16, 16, 28, 48, 49], ![99, 99, 171, 291, 297], 3272493/10^8, 261254699/10^8⟩
theorem cell4778_ok : cell4778.linearCheck = true ∨ cell4778.check = true :=
  Or.inr (by decide +kernel)

def cell4779 : QuadraticCell :=
  ⟨96, ![16, 16, 29, 48, 48], ![99, 99, 177, 291, 291], 3272493/10^8, 266577749/10^8⟩
theorem cell4779_ok : cell4779.linearCheck = true ∨ cell4779.check = true :=
  Or.inl (by decide +kernel)

def cell4780 : QuadraticCell :=
  ⟨96, ![16, 16, 29, 48, 49], ![99, 99, 177, 291, 297], 3272493/10^8, 260060098/10^8⟩
theorem cell4780_ok : cell4780.linearCheck = true ∨ cell4780.check = true :=
  Or.inr (by decide +kernel)

def cell4781 : QuadraticCell :=
  ⟨96, ![16, 17, 24, 48, 48], ![99, 105, 147, 291, 291], 3272493/10^8, 273080032/10^8⟩
theorem cell4781_ok : cell4781.linearCheck = true ∨ cell4781.check = true :=
  Or.inl (by decide +kernel)

def cell4782 : QuadraticCell :=
  ⟨96, ![16, 17, 24, 48, 49], ![99, 105, 147, 291, 297], 3272493/10^8, 266536651/10^8⟩
theorem cell4782_ok : cell4782.linearCheck = true ∨ cell4782.check = true :=
  Or.inl (by decide +kernel)

def cell4783 : QuadraticCell :=
  ⟨96, ![16, 17, 24, 49, 49], ![99, 105, 147, 297, 297], 3272493/10^8, 259993291/10^8⟩
theorem cell4783_ok : cell4783.linearCheck = true ∨ cell4783.check = true :=
  Or.inr (by decide +kernel)

def cell4784 : QuadraticCell :=
  ⟨96, ![16, 17, 25, 48, 48], ![99, 105, 153, 291, 291], 3272493/10^8, 273083880/10^8⟩
theorem cell4784_ok : cell4784.linearCheck = true ∨ cell4784.check = true :=
  Or.inl (by decide +kernel)

def cell4785 : QuadraticCell :=
  ⟨96, ![16, 17, 25, 48, 49], ![99, 105, 153, 291, 297], 3272493/10^8, 266540593/10^8⟩
theorem cell4785_ok : cell4785.linearCheck = true ∨ cell4785.check = true :=
  Or.inl (by decide +kernel)

def cell4786 : QuadraticCell :=
  ⟨96, ![16, 17, 25, 49, 49], ![99, 105, 153, 297, 297], 3272493/10^8, 259997333/10^8⟩
theorem cell4786_ok : cell4786.linearCheck = true ∨ cell4786.check = true :=
  Or.inr (by decide +kernel)

def cell4787 : QuadraticCell :=
  ⟨96, ![16, 17, 26, 48, 48], ![99, 105, 159, 291, 291], 3272493/10^8, 272816275/10^8⟩
theorem cell4787_ok : cell4787.linearCheck = true ∨ cell4787.check = true :=
  Or.inl (by decide +kernel)

def cell4788 : QuadraticCell :=
  ⟨96, ![16, 17, 26, 48, 49], ![99, 105, 159, 291, 297], 3272493/10^8, 266276930/10^8⟩
theorem cell4788_ok : cell4788.linearCheck = true ∨ cell4788.check = true :=
  Or.inl (by decide +kernel)

def cell4789 : QuadraticCell :=
  ⟨96, ![16, 17, 26, 49, 49], ![99, 105, 159, 297, 297], 3272493/10^8, 259737810/10^8⟩
theorem cell4789_ok : cell4789.linearCheck = true ∨ cell4789.check = true :=
  Or.inr (by decide +kernel)

def cell4790 : QuadraticCell :=
  ⟨96, ![16, 17, 27, 48, 48], ![99, 105, 165, 291, 291], 3272493/10^8, 272277567/10^8⟩
theorem cell4790_ok : cell4790.linearCheck = true ∨ cell4790.check = true :=
  Or.inl (by decide +kernel)

def cell4791 : QuadraticCell :=
  ⟨96, ![16, 17, 27, 48, 49], ![99, 105, 165, 291, 297], 3272493/10^8, 265745998/10^8⟩
theorem cell4791_ok : cell4791.linearCheck = true ∨ cell4791.check = true :=
  Or.inl (by decide +kernel)

def cell4792 : QuadraticCell :=
  ⟨96, ![16, 17, 27, 49, 49], ![99, 105, 165, 297, 297], 3272493/10^8, 259215047/10^8⟩
theorem cell4792_ok : cell4792.linearCheck = true ∨ cell4792.check = true :=
  Or.inr (by decide +kernel)

def cell4793 : QuadraticCell :=
  ⟨96, ![16, 17, 28, 48, 48], ![99, 105, 171, 291, 291], 3272493/10^8, 271468457/10^8⟩
theorem cell4793_ok : cell4793.linearCheck = true ∨ cell4793.check = true :=
  Or.inl (by decide +kernel)

def cell4794 : QuadraticCell :=
  ⟨96, ![16, 17, 28, 48, 49], ![99, 105, 171, 291, 297], 3272493/10^8, 264948473/10^8⟩
theorem cell4794_ok : cell4794.linearCheck = true ∨ cell4794.check = true :=
  Or.inl (by decide +kernel)

def cell4795 : QuadraticCell :=
  ⟨96, ![16, 17, 28, 49, 49], ![99, 105, 171, 297, 297], 3272493/10^8, 258429694/10^8⟩
theorem cell4795_ok : cell4795.linearCheck = true ∨ cell4795.check = true :=
  Or.inr (by decide +kernel)

def cell4796 : QuadraticCell :=
  ⟨96, ![16, 17, 29, 48, 48], ![99, 105, 177, 291, 291], 3272493/10^8, 270390001/10^8⟩
theorem cell4796_ok : cell4796.linearCheck = true ∨ cell4796.check = true :=
  Or.inl (by decide +kernel)

def cell4797 : QuadraticCell :=
  ⟨96, ![16, 17, 29, 48, 49], ![99, 105, 177, 291, 297], 3272493/10^8, 263885371/10^8⟩
theorem cell4797_ok : cell4797.linearCheck = true ∨ cell4797.check = true :=
  Or.inl (by decide +kernel)

def cell4798 : QuadraticCell :=
  ⟨96, ![16, 17, 29, 49, 49], ![99, 105, 177, 297, 297], 3272493/10^8, 257382727/10^8⟩
theorem cell4798_ok : cell4798.linearCheck = true ∨ cell4798.check = true :=
  Or.inr (by decide +kernel)

def cell4799 : QuadraticCell :=
  ⟨96, ![16, 18, 26, 48, 50], ![99, 111, 159, 291, 303], 3272493/10^8, 262906569/10^8⟩
theorem cell4799_ok : cell4799.linearCheck = true ∨ cell4799.check = true :=
  Or.inl (by decide +kernel)

def cell4800 : QuadraticCell :=
  ⟨96, ![16, 18, 26, 48, 51], ![99, 111, 159, 291, 309], 3272493/10^8, 256380273/10^8⟩
theorem cell4800_ok : cell4800.linearCheck = true ∨ cell4800.check = true :=
  Or.inr (by decide +kernel)

def cell4801 : QuadraticCell :=
  ⟨96, ![16, 18, 26, 49, 50], ![99, 111, 159, 297, 303], 3272493/10^8, 256374280/10^8⟩
theorem cell4801_ok : cell4801.linearCheck = true ∨ cell4801.check = true :=
  Or.inr (by decide +kernel)

def cell4802 : QuadraticCell :=
  ⟨96, ![16, 18, 27, 48, 50], ![99, 111, 165, 291, 303], 3272493/10^8, 262515156/10^8⟩
theorem cell4802_ok : cell4802.linearCheck = true ∨ cell4802.check = true :=
  Or.inl (by decide +kernel)

def cell4803 : QuadraticCell :=
  ⟨96, ![16, 18, 28, 48, 50], ![99, 111, 171, 291, 303], 3272493/10^8, 261858910/10^8⟩
theorem cell4803_ok : cell4803.linearCheck = true ∨ cell4803.check = true :=
  Or.inl (by decide +kernel)

def cell4804 : QuadraticCell :=
  ⟨96, ![16, 18, 29, 48, 50], ![99, 111, 177, 291, 303], 3272493/10^8, 260938656/10^8⟩
theorem cell4804_ok : cell4804.linearCheck = true ∨ cell4804.check = true :=
  Or.inr (by decide +kernel)

def cell4805 : QuadraticCell :=
  ⟨96, ![16, 18, 30, 48, 50], ![99, 111, 183, 291, 303], 3272493/10^8, 259755554/10^8⟩
theorem cell4805_ok : cell4805.linearCheck = true ∨ cell4805.check = true :=
  Or.inr (by decide +kernel)

def cell4806 : QuadraticCell :=
  ⟨96, ![16, 18, 31, 48, 50], ![99, 111, 189, 291, 303], 3272493/10^8, 258311100/10^8⟩
theorem cell4806_ok : cell4806.linearCheck = true ∨ cell4806.check = true :=
  Or.inr (by decide +kernel)

def cell4807 : QuadraticCell :=
  ⟨96, ![16, 18, 31, 51, 51], ![99, 111, 189, 309, 309], 3272493/10^8, 232321459/10^8⟩
theorem cell4807_ok : cell4807.linearCheck = true ∨ cell4807.check = true :=
  Or.inr (by decide +kernel)

def cell4808 : QuadraticCell :=
  ⟨96, ![16, 19, 26, 48, 50], ![99, 117, 159, 291, 303], 3272493/10^8, 265825916/10^8⟩
theorem cell4808_ok : cell4808.linearCheck = true ∨ cell4808.check = true :=
  Or.inl (by decide +kernel)

def cell4809 : QuadraticCell :=
  ⟨96, ![16, 19, 26, 48, 51], ![99, 117, 159, 291, 309], 3272493/10^8, 259290525/10^8⟩
theorem cell4809_ok : cell4809.linearCheck = true ∨ cell4809.check = true :=
  Or.inr (by decide +kernel)

def cell4810 : QuadraticCell :=
  ⟨96, ![16, 19, 26, 49, 50], ![99, 117, 159, 297, 303], 3272493/10^8, 259303973/10^8⟩
theorem cell4810_ok : cell4810.linearCheck = true ∨ cell4810.check = true :=
  Or.inr (by decide +kernel)

def cell4811 : QuadraticCell :=
  ⟨96, ![16, 19, 27, 48, 50], ![99, 117, 165, 291, 303], 3272493/10^8, 265578481/10^8⟩
theorem cell4811_ok : cell4811.linearCheck = true ∨ cell4811.check = true :=
  Or.inl (by decide +kernel)

def cell4812 : QuadraticCell :=
  ⟨96, ![16, 19, 27, 48, 51], ![99, 117, 165, 291, 309], 3272493/10^8, 259036848/10^8⟩
theorem cell4812_ok : cell4812.linearCheck = true ∨ cell4812.check = true :=
  Or.inr (by decide +kernel)

def cell4813 : QuadraticCell :=
  ⟨96, ![16, 19, 27, 49, 50], ![99, 117, 165, 297, 303], 3272493/10^8, 259071884/10^8⟩
theorem cell4813_ok : cell4813.linearCheck = true ∨ cell4813.check = true :=
  Or.inr (by decide +kernel)

def cell4814 : QuadraticCell :=
  ⟨96, ![16, 19, 28, 48, 50], ![99, 117, 171, 291, 303], 3272493/10^8, 265064183/10^8⟩
theorem cell4814_ok : cell4814.linearCheck = true ∨ cell4814.check = true :=
  Or.inl (by decide +kernel)

def cell4815 : QuadraticCell :=
  ⟨96, ![16, 19, 28, 48, 51], ![99, 117, 171, 291, 309], 3272493/10^8, 258520369/10^8⟩
theorem cell4815_ok : cell4815.linearCheck = true ∨ cell4815.check = true :=
  Or.inr (by decide +kernel)

def cell4816 : QuadraticCell :=
  ⟨96, ![16, 19, 28, 49, 50], ![99, 117, 171, 297, 303], 3272493/10^8, 258576953/10^8⟩
theorem cell4816_ok : cell4816.linearCheck = true ∨ cell4816.check = true :=
  Or.inr (by decide +kernel)

def cell4817 : QuadraticCell :=
  ⟨96, ![16, 19, 29, 48, 50], ![99, 117, 177, 291, 303], 3272493/10^8, 264283673/10^8⟩
theorem cell4817_ok : cell4817.linearCheck = true ∨ cell4817.check = true :=
  Or.inl (by decide +kernel)

def cell4818 : QuadraticCell :=
  ⟨96, ![16, 19, 29, 48, 51], ![99, 117, 177, 291, 309], 3272493/10^8, 257741728/10^8⟩
theorem cell4818_ok : cell4818.linearCheck = true ∨ cell4818.check = true :=
  Or.inr (by decide +kernel)

def cell4819 : QuadraticCell :=
  ⟨96, ![16, 19, 29, 49, 50], ![99, 117, 177, 297, 303], 3272493/10^8, 257819793/10^8⟩
theorem cell4819_ok : cell4819.linearCheck = true ∨ cell4819.check = true :=
  Or.inr (by decide +kernel)

def cell4820 : QuadraticCell :=
  ⟨96, ![16, 19, 30, 48, 50], ![99, 117, 183, 291, 303], 3272493/10^8, 263237944/10^8⟩
theorem cell4820_ok : cell4820.linearCheck = true ∨ cell4820.check = true :=
  Or.inl (by decide +kernel)

def cell4821 : QuadraticCell :=
  ⟨96, ![16, 19, 31, 48, 50], ![99, 117, 189, 291, 303], 3272493/10^8, 261928330/10^8⟩
theorem cell4821_ok : cell4821.linearCheck = true ∨ cell4821.check = true :=
  Or.inl (by decide +kernel)

def cell4822 : QuadraticCell :=
  ⟨96, ![16, 20, 30, 52, 52], ![99, 123, 183, 315, 315], 3272493/10^8, 227453938/10^8⟩
theorem cell4822_ok : cell4822.linearCheck = true ∨ cell4822.check = true :=
  Or.inl (by decide +kernel)

def cell4823 : QuadraticCell :=
  ⟨96, ![16, 20, 30, 52, 53], ![99, 123, 183, 315, 321], 3272493/10^8, 220917709/10^8⟩
theorem cell4823_ok : cell4823.linearCheck = true ∨ cell4823.check = true :=
  Or.inl (by decide +kernel)

def cell4824 : QuadraticCell :=
  ⟨96, ![16, 20, 30, 53, 53], ![99, 123, 183, 321, 321], 3272493/10^8, 214381943/10^8⟩
theorem cell4824_ok : cell4824.linearCheck = true ∨ cell4824.check = true :=
  Or.inl (by decide +kernel)

def cell4825 : QuadraticCell :=
  ⟨96, ![16, 20, 31, 52, 52], ![99, 123, 189, 315, 315], 3272493/10^8, 226384564/10^8⟩
theorem cell4825_ok : cell4825.linearCheck = true ∨ cell4825.check = true :=
  Or.inl (by decide +kernel)

def cell4826 : QuadraticCell :=
  ⟨96, ![16, 20, 31, 52, 53], ![99, 123, 189, 315, 321], 3272493/10^8, 219841965/10^8⟩
theorem cell4826_ok : cell4826.linearCheck = true ∨ cell4826.check = true :=
  Or.inl (by decide +kernel)

def cell4827 : QuadraticCell :=
  ⟨96, ![16, 20, 31, 53, 53], ![99, 123, 189, 321, 321], 3272493/10^8, 213299441/10^8⟩
theorem cell4827_ok : cell4827.linearCheck = true ∨ cell4827.check = true :=
  Or.inl (by decide +kernel)

def cell4828 : QuadraticCell :=
  ⟨96, ![16, 20, 32, 52, 52], ![99, 123, 195, 315, 315], 3272493/10^8, 225076947/10^8⟩
theorem cell4828_ok : cell4828.linearCheck = true ∨ cell4828.check = true :=
  Or.inl (by decide +kernel)

def cell4829 : QuadraticCell :=
  ⟨96, ![16, 20, 32, 52, 53], ![99, 123, 195, 315, 321], 3272493/10^8, 218533428/10^8⟩
theorem cell4829_ok : cell4829.linearCheck = true ∨ cell4829.check = true :=
  Or.inl (by decide +kernel)

def cell4830 : QuadraticCell :=
  ⟨96, ![16, 20, 32, 53, 53], ![99, 123, 195, 321, 321], 3272493/10^8, 211989927/10^8⟩
theorem cell4830_ok : cell4830.linearCheck = true ∨ cell4830.check = true :=
  Or.inl (by decide +kernel)

def cell4831 : QuadraticCell :=
  ⟨96, ![16, 20, 33, 52, 52], ![99, 123, 201, 315, 315], 3272493/10^8, 223532562/10^8⟩
theorem cell4831_ok : cell4831.linearCheck = true ∨ cell4831.check = true :=
  Or.inl (by decide +kernel)

def cell4832 : QuadraticCell :=
  ⟨96, ![16, 20, 33, 52, 53], ![99, 123, 201, 315, 321], 3272493/10^8, 216993547/10^8⟩
theorem cell4832_ok : cell4832.linearCheck = true ∨ cell4832.check = true :=
  Or.inl (by decide +kernel)

def cell4833 : QuadraticCell :=
  ⟨96, ![16, 20, 33, 53, 53], ![99, 123, 201, 321, 321], 3272493/10^8, 210454830/10^8⟩
theorem cell4833_ok : cell4833.linearCheck = true ∨ cell4833.check = true :=
  Or.inl (by decide +kernel)

def cell4834 : QuadraticCell :=
  ⟨96, ![16, 21, 30, 52, 52], ![99, 129, 183, 315, 315], 3272493/10^8, 230526662/10^8⟩
theorem cell4834_ok : cell4834.linearCheck = true ∨ cell4834.check = true :=
  Or.inr (by decide +kernel)

def cell4835 : QuadraticCell :=
  ⟨96, ![16, 21, 30, 52, 53], ![99, 129, 183, 315, 321], 3272493/10^8, 223984510/10^8⟩
theorem cell4835_ok : cell4835.linearCheck = true ∨ cell4835.check = true :=
  Or.inl (by decide +kernel)

def cell4836 : QuadraticCell :=
  ⟨96, ![16, 21, 30, 53, 53], ![99, 129, 183, 321, 321], 3272493/10^8, 217442458/10^8⟩
theorem cell4836_ok : cell4836.linearCheck = true ∨ cell4836.check = true :=
  Or.inl (by decide +kernel)

def cell4837 : QuadraticCell :=
  ⟨96, ![16, 21, 31, 52, 52], ![99, 129, 189, 315, 315], 3272493/10^8, 229619607/10^8⟩
theorem cell4837_ok : cell4837.linearCheck = true ∨ cell4837.check = true :=
  Or.inr (by decide +kernel)

def cell4838 : QuadraticCell :=
  ⟨96, ![16, 21, 31, 52, 53], ![99, 129, 189, 315, 321], 3272493/10^8, 223075909/10^8⟩
theorem cell4838_ok : cell4838.linearCheck = true ∨ cell4838.check = true :=
  Or.inl (by decide +kernel)

def cell4839 : QuadraticCell :=
  ⟨96, ![16, 21, 31, 53, 53], ![99, 129, 189, 321, 321], 3272493/10^8, 216532218/10^8⟩
theorem cell4839_ok : cell4839.linearCheck = true ∨ cell4839.check = true :=
  Or.inl (by decide +kernel)

def cell4840 : QuadraticCell :=
  ⟨96, ![16, 21, 32, 52, 52], ![99, 129, 195, 315, 315], 3272493/10^8, 228471476/10^8⟩
theorem cell4840_ok : cell4840.linearCheck = true ∨ cell4840.check = true :=
  Or.inl (by decide +kernel)

def cell4841 : QuadraticCell :=
  ⟨96, ![16, 21, 32, 52, 53], ![99, 129, 195, 315, 321], 3272493/10^8, 221931568/10^8⟩
theorem cell4841_ok : cell4841.linearCheck = true ∨ cell4841.check = true :=
  Or.inl (by decide +kernel)

def cell4842 : QuadraticCell :=
  ⟨96, ![16, 21, 32, 53, 53], ![99, 129, 195, 321, 321], 3272493/10^8, 215391897/10^8⟩
theorem cell4842_ok : cell4842.linearCheck = true ∨ cell4842.check = true :=
  Or.inl (by decide +kernel)

def cell4843 : QuadraticCell :=
  ⟨96, ![16, 21, 33, 52, 52], ![99, 129, 201, 315, 315], 3272493/10^8, 227083571/10^8⟩
theorem cell4843_ok : cell4843.linearCheck = true ∨ cell4843.check = true :=
  Or.inl (by decide +kernel)

def cell4844 : QuadraticCell :=
  ⟨96, ![16, 21, 33, 52, 53], ![99, 129, 201, 315, 321], 3272493/10^8, 220552760/10^8⟩
theorem cell4844_ok : cell4844.linearCheck = true ∨ cell4844.check = true :=
  Or.inl (by decide +kernel)

def cell4845 : QuadraticCell :=
  ⟨96, ![16, 21, 33, 53, 53], ![99, 129, 201, 321, 321], 3272493/10^8, 214022743/10^8⟩
theorem cell4845_ok : cell4845.linearCheck = true ∨ cell4845.check = true :=
  Or.inl (by decide +kernel)

def cell4846 : QuadraticCell :=
  ⟨96, ![17, 17, 24, 48, 48], ![105, 105, 147, 291, 291], 3272493/10^8, 276346034/10^8⟩
theorem cell4846_ok : cell4846.linearCheck = true ∨ cell4846.check = true :=
  Or.inl (by decide +kernel)

def cell4847 : QuadraticCell :=
  ⟨96, ![17, 17, 24, 48, 49], ![105, 105, 147, 291, 297], 3272493/10^8, 269802504/10^8⟩
theorem cell4847_ok : cell4847.linearCheck = true ∨ cell4847.check = true :=
  Or.inl (by decide +kernel)

def cell4848 : QuadraticCell :=
  ⟨96, ![17, 17, 24, 49, 49], ![105, 105, 147, 297, 297], 3272493/10^8, 263258988/10^8⟩
theorem cell4848_ok : cell4848.linearCheck = true ∨ cell4848.check = true :=
  Or.inl (by decide +kernel)

def cell4849 : QuadraticCell :=
  ⟨96, ![17, 17, 25, 48, 48], ![105, 105, 153, 291, 291], 3272493/10^8, 276483998/10^8⟩
theorem cell4849_ok : cell4849.linearCheck = true ∨ cell4849.check = true :=
  Or.inl (by decide +kernel)

def cell4850 : QuadraticCell :=
  ⟨96, ![17, 17, 25, 48, 49], ![105, 105, 153, 291, 297], 3272493/10^8, 269943812/10^8⟩
theorem cell4850_ok : cell4850.linearCheck = true ∨ cell4850.check = true :=
  Or.inl (by decide +kernel)

def cell4851 : QuadraticCell :=
  ⟨96, ![17, 17, 25, 49, 49], ![105, 105, 153, 297, 297], 3272493/10^8, 263403807/10^8⟩
theorem cell4851_ok : cell4851.linearCheck = true ∨ cell4851.check = true :=
  Or.inl (by decide +kernel)

def cell4852 : QuadraticCell :=
  ⟨96, ![17, 17, 26, 48, 48], ![105, 105, 159, 291, 291], 3272493/10^8, 276348557/10^8⟩
theorem cell4852_ok : cell4852.linearCheck = true ∨ cell4852.check = true :=
  Or.inl (by decide +kernel)

def cell4853 : QuadraticCell :=
  ⟨96, ![17, 17, 26, 48, 49], ![105, 105, 159, 291, 297], 3272493/10^8, 269815468/10^8⟩
theorem cell4853_ok : cell4853.linearCheck = true ∨ cell4853.check = true :=
  Or.inl (by decide +kernel)

def cell4854 : QuadraticCell :=
  ⟨96, ![17, 17, 26, 49, 49], ![105, 105, 159, 297, 297], 3272493/10^8, 263282912/10^8⟩
theorem cell4854_ok : cell4854.linearCheck = true ∨ cell4854.check = true :=
  Or.inl (by decide +kernel)

def cell4855 : QuadraticCell :=
  ⟨96, ![17, 17, 27, 48, 48], ![105, 105, 165, 291, 291], 3272493/10^8, 275939892/10^8⟩
theorem cell4855_ok : cell4855.linearCheck = true ∨ cell4855.check = true :=
  Or.inl (by decide +kernel)

def cell4856 : QuadraticCell :=
  ⟨96, ![17, 17, 27, 48, 49], ![105, 105, 165, 291, 297], 3272493/10^8, 269417639/10^8⟩
theorem cell4856_ok : cell4856.linearCheck = true ∨ cell4856.check = true :=
  Or.inl (by decide +kernel)

def cell4857 : QuadraticCell :=
  ⟨96, ![17, 17, 27, 49, 49], ![105, 105, 165, 297, 297], 3272493/10^8, 262896459/10^8⟩
theorem cell4857_ok : cell4857.linearCheck = true ∨ cell4857.check = true :=
  Or.inl (by decide +kernel)

def cell4858 : QuadraticCell :=
  ⟨96, ![17, 17, 28, 48, 48], ![105, 105, 171, 291, 291], 3272493/10^8, 275258539/10^8⟩
theorem cell4858_ok : cell4858.linearCheck = true ∨ cell4858.check = true :=
  Or.inl (by decide +kernel)

def cell4859 : QuadraticCell :=
  ⟨96, ![17, 17, 28, 48, 49], ![105, 105, 171, 291, 297], 3272493/10^8, 268750836/10^8⟩
theorem cell4859_ok : cell4859.linearCheck = true ∨ cell4859.check = true :=
  Or.inl (by decide +kernel)

def cell4860 : QuadraticCell :=
  ⟨96, ![17, 17, 28, 49, 49], ![105, 105, 171, 297, 297], 3272493/10^8, 262244931/10^8⟩
theorem cell4860_ok : cell4860.linearCheck = true ∨ cell4860.check = true :=
  Or.inl (by decide +kernel)

def cell4861 : QuadraticCell :=
  ⟨96, ![17, 17, 29, 48, 48], ![105, 105, 177, 291, 291], 3272493/10^8, 274305399/10^8⟩
theorem cell4861_ok : cell4861.linearCheck = true ∨ cell4861.check = true :=
  Or.inl (by decide +kernel)

def cell4862 : QuadraticCell :=
  ⟨96, ![17, 17, 29, 48, 49], ![105, 105, 177, 291, 297], 3272493/10^8, 267815919/10^8⟩
theorem cell4862_ok : cell4862.linearCheck = true ∨ cell4862.check = true :=
  Or.inl (by decide +kernel)

def cell4863 : QuadraticCell :=
  ⟨96, ![17, 17, 29, 49, 49], ![105, 105, 177, 297, 297], 3272493/10^8, 261329149/10^8⟩
theorem cell4863_ok : cell4863.linearCheck = true ∨ cell4863.check = true :=
  Or.inl (by decide +kernel)

def cell4864 : QuadraticCell :=
  ⟨96, ![17, 18, 26, 48, 50], ![105, 111, 159, 291, 303], 3272493/10^8, 266560925/10^8⟩
theorem cell4864_ok : cell4864.linearCheck = true ∨ cell4864.check = true :=
  Or.inl (by decide +kernel)

def cell4865 : QuadraticCell :=
  ⟨96, ![17, 18, 26, 48, 51], ![105, 111, 159, 291, 309], 3272493/10^8, 260026097/10^8⟩
theorem cell4865_ok : cell4865.linearCheck = true ∨ cell4865.check = true :=
  Or.inr (by decide +kernel)

def cell4866 : QuadraticCell :=
  ⟨96, ![17, 18, 26, 49, 50], ![105, 111, 159, 297, 303], 3272493/10^8, 260038098/10^8⟩
theorem cell4866_ok : cell4866.linearCheck = true ∨ cell4866.check = true :=
  Or.inr (by decide +kernel)

def cell4867 : QuadraticCell :=
  ⟨96, ![17, 18, 27, 48, 50], ![105, 111, 165, 291, 303], 3272493/10^8, 266302488/10^8⟩
theorem cell4867_ok : cell4867.linearCheck = true ∨ cell4867.check = true :=
  Or.inl (by decide +kernel)

def cell4868 : QuadraticCell :=
  ⟨96, ![17, 18, 27, 48, 51], ![105, 111, 165, 291, 309], 3272493/10^8, 259761158/10^8⟩
theorem cell4868_ok : cell4868.linearCheck = true ∨ cell4868.check = true :=
  Or.inr (by decide +kernel)

def cell4869 : QuadraticCell :=
  ⟨96, ![17, 18, 27, 49, 50], ![105, 111, 165, 297, 303], 3272493/10^8, 259794687/10^8⟩
theorem cell4869_ok : cell4869.linearCheck = true ∨ cell4869.check = true :=
  Or.inr (by decide +kernel)

def cell4870 : QuadraticCell :=
  ⟨96, ![17, 18, 28, 48, 50], ![105, 111, 171, 291, 303], 3272493/10^8, 265776761/10^8⟩
theorem cell4870_ok : cell4870.linearCheck = true ∨ cell4870.check = true :=
  Or.inl (by decide +kernel)

def cell4871 : QuadraticCell :=
  ⟨96, ![17, 18, 28, 48, 51], ![105, 111, 171, 291, 309], 3272493/10^8, 259232969/10^8⟩
theorem cell4871_ok : cell4871.linearCheck = true ∨ cell4871.check = true :=
  Or.inr (by decide +kernel)

def cell4872 : QuadraticCell :=
  ⟨96, ![17, 18, 28, 49, 50], ![105, 111, 171, 297, 303], 3272493/10^8, 259287985/10^8⟩
theorem cell4872_ok : cell4872.linearCheck = true ∨ cell4872.check = true :=
  Or.inr (by decide +kernel)

def cell4873 : QuadraticCell :=
  ⟨96, ![17, 18, 29, 48, 50], ![105, 111, 177, 291, 303], 3272493/10^8, 264984413/10^8⟩
theorem cell4873_ok : cell4873.linearCheck = true ∨ cell4873.check = true :=
  Or.inl (by decide +kernel)

def cell4874 : QuadraticCell :=
  ⟨96, ![17, 18, 29, 48, 51], ![105, 111, 177, 291, 309], 3272493/10^8, 258442185/10^8⟩
theorem cell4874_ok : cell4874.linearCheck = true ∨ cell4874.check = true :=
  Or.inr (by decide +kernel)

def cell4875 : QuadraticCell :=
  ⟨96, ![17, 18, 29, 49, 50], ![105, 111, 177, 297, 303], 3272493/10^8, 258518621/10^8⟩
theorem cell4875_ok : cell4875.linearCheck = true ∨ cell4875.check = true :=
  Or.inr (by decide +kernel)

def cell4876 : QuadraticCell :=
  ⟨96, ![17, 18, 30, 48, 50], ![105, 111, 183, 291, 303], 3272493/10^8, 263926453/10^8⟩
theorem cell4876_ok : cell4876.linearCheck = true ∨ cell4876.check = true :=
  Or.inl (by decide +kernel)

def cell4877 : QuadraticCell :=
  ⟨96, ![17, 18, 30, 48, 51], ![105, 111, 183, 291, 309], 3272493/10^8, 257389792/10^8⟩
theorem cell4877_ok : cell4877.linearCheck = true ∨ cell4877.check = true :=
  Or.inr (by decide +kernel)

def cell4878 : QuadraticCell :=
  ⟨96, ![17, 18, 30, 49, 50], ![105, 111, 183, 297, 303], 3272493/10^8, 257487554/10^8⟩
theorem cell4878_ok : cell4878.linearCheck = true ∨ cell4878.check = true :=
  Or.inr (by decide +kernel)

def cell4879 : QuadraticCell :=
  ⟨96, ![17, 18, 31, 48, 50], ![105, 111, 189, 291, 303], 3272493/10^8, 262604237/10^8⟩
theorem cell4879_ok : cell4879.linearCheck = true ∨ cell4879.check = true :=
  Or.inl (by decide +kernel)

def cell4880 : QuadraticCell :=
  ⟨96, ![17, 19, 26, 48, 50], ![105, 117, 159, 291, 303], 3272493/10^8, 269598202/10^8⟩
theorem cell4880_ok : cell4880.linearCheck = true ∨ cell4880.check = true :=
  Or.inl (by decide +kernel)

def cell4881 : QuadraticCell :=
  ⟨96, ![17, 19, 26, 48, 51], ![105, 117, 159, 291, 309], 3272493/10^8, 263057433/10^8⟩
theorem cell4881_ok : cell4881.linearCheck = true ∨ cell4881.check = true :=
  Or.inl (by decide +kernel)

def cell4882 : QuadraticCell :=
  ⟨96, ![17, 19, 26, 49, 50], ![105, 117, 159, 297, 303], 3272493/10^8, 263088392/10^8⟩
theorem cell4882_ok : cell4882.linearCheck = true ∨ cell4882.check = true :=
  Or.inl (by decide +kernel)

def cell4883 : QuadraticCell :=
  ⟨96, ![17, 19, 26, 49, 51], ![105, 117, 159, 297, 309], 3272493/10^8, 256547140/10^8⟩
theorem cell4883_ok : cell4883.linearCheck = true ∨ cell4883.check = true :=
  Or.inr (by decide +kernel)

def cell4884 : QuadraticCell :=
  ⟨96, ![17, 19, 27, 48, 50], ![105, 117, 165, 291, 303], 3272493/10^8, 269480329/10^8⟩
theorem cell4884_ok : cell4884.linearCheck = true ∨ cell4884.check = true :=
  Or.inl (by decide +kernel)

def cell4885 : QuadraticCell :=
  ⟨96, ![17, 19, 27, 48, 51], ![105, 117, 165, 291, 309], 3272493/10^8, 262936628/10^8⟩
theorem cell4885_ok : cell4885.linearCheck = true ∨ cell4885.check = true :=
  Or.inl (by decide +kernel)

def cell4886 : QuadraticCell :=
  ⟨96, ![17, 19, 27, 49, 50], ![105, 117, 165, 297, 303], 3272493/10^8, 262988855/10^8⟩
theorem cell4886_ok : cell4886.linearCheck = true ∨ cell4886.check = true :=
  Or.inl (by decide +kernel)

def cell4887 : QuadraticCell :=
  ⟨96, ![17, 19, 27, 49, 51], ![105, 117, 165, 297, 309], 3272493/10^8, 256445065/10^8⟩
theorem cell4887_ok : cell4887.linearCheck = true ∨ cell4887.check = true :=
  Or.inr (by decide +kernel)

def cell4888 : QuadraticCell :=
  ⟨96, ![17, 19, 28, 48, 50], ![105, 117, 171, 291, 303], 3272493/10^8, 269093160/10^8⟩
theorem cell4888_ok : cell4888.linearCheck = true ∨ cell4888.check = true :=
  Or.inl (by decide +kernel)

def cell4889 : QuadraticCell :=
  ⟨96, ![17, 19, 28, 48, 51], ![105, 117, 171, 291, 309], 3272493/10^8, 262550477/10^8⟩
theorem cell4889_ok : cell4889.linearCheck = true ∨ cell4889.check = true :=
  Or.inl (by decide +kernel)

def cell4890 : QuadraticCell :=
  ⟨96, ![17, 19, 28, 49, 50], ![105, 117, 171, 297, 303], 3272493/10^8, 262623928/10^8⟩
theorem cell4890_ok : cell4890.linearCheck = true ∨ cell4890.check = true :=
  Or.inl (by decide +kernel)

def cell4891 : QuadraticCell :=
  ⟨96, ![17, 19, 29, 48, 50], ![105, 117, 177, 291, 303], 3272493/10^8, 268437193/10^8⟩
theorem cell4891_ok : cell4891.linearCheck = true ∨ cell4891.check = true :=
  Or.inl (by decide +kernel)

def cell4892 : QuadraticCell :=
  ⟨96, ![17, 19, 29, 48, 51], ![105, 117, 177, 291, 309], 3272493/10^8, 261899464/10^8⟩
theorem cell4892_ok : cell4892.linearCheck = true ∨ cell4892.check = true :=
  Or.inl (by decide +kernel)

def cell4893 : QuadraticCell :=
  ⟨96, ![17, 19, 29, 49, 50], ![105, 117, 177, 297, 303], 3272493/10^8, 261994067/10^8⟩
theorem cell4893_ok : cell4893.linearCheck = true ∨ cell4893.check = true :=
  Or.inl (by decide +kernel)

def cell4894 : QuadraticCell :=
  ⟨96, ![17, 19, 30, 48, 50], ![105, 117, 183, 291, 303], 3272493/10^8, 267513271/10^8⟩
theorem cell4894_ok : cell4894.linearCheck = true ∨ cell4894.check = true :=
  Or.inl (by decide +kernel)

def cell4895 : QuadraticCell :=
  ⟨96, ![17, 19, 30, 48, 51], ![105, 117, 183, 291, 309], 3272493/10^8, 260984408/10^8⟩
theorem cell4895_ok : cell4895.linearCheck = true ∨ cell4895.check = true :=
  Or.inr (by decide +kernel)

def cell4896 : QuadraticCell :=
  ⟨96, ![17, 19, 30, 49, 50], ![105, 117, 183, 297, 303], 3272493/10^8, 261100065/10^8⟩
theorem cell4896_ok : cell4896.linearCheck = true ∨ cell4896.check = true :=
  Or.inr (by decide +kernel)

def cell4897 : QuadraticCell :=
  ⟨96, ![17, 19, 31, 48, 50], ![105, 117, 189, 291, 303], 3272493/10^8, 266322589/10^8⟩
theorem cell4897_ok : cell4897.linearCheck = true ∨ cell4897.check = true :=
  Or.inl (by decide +kernel)

def cell4898 : QuadraticCell :=
  ⟨96, ![17, 19, 31, 48, 51], ![105, 117, 189, 291, 309], 3272493/10^8, 259806464/10^8⟩
theorem cell4898_ok : cell4898.linearCheck = true ∨ cell4898.check = true :=
  Or.inr (by decide +kernel)

def cell4899 : QuadraticCell :=
  ⟨96, ![17, 19, 31, 49, 50], ![105, 117, 189, 297, 303], 3272493/10^8, 259943050/10^8⟩
theorem cell4899_ok : cell4899.linearCheck = true ∨ cell4899.check = true :=
  Or.inr (by decide +kernel)

def cell4900 : QuadraticCell :=
  ⟨96, ![17, 20, 30, 52, 52], ![105, 123, 183, 315, 315], 3272493/10^8, 231906911/10^8⟩
theorem cell4900_ok : cell4900.linearCheck = true ∨ cell4900.check = true :=
  Or.inr (by decide +kernel)

def cell4901 : QuadraticCell :=
  ⟨96, ![17, 20, 30, 52, 53], ![105, 123, 183, 315, 321], 3272493/10^8, 225365474/10^8⟩
theorem cell4901_ok : cell4901.linearCheck = true ∨ cell4901.check = true :=
  Or.inl (by decide +kernel)

def cell4902 : QuadraticCell :=
  ⟨96, ![17, 20, 30, 53, 53], ![105, 123, 183, 321, 321], 3272493/10^8, 218824179/10^8⟩
theorem cell4902_ok : cell4902.linearCheck = true ∨ cell4902.check = true :=
  Or.inl (by decide +kernel)

def cell4903 : QuadraticCell :=
  ⟨96, ![17, 20, 31, 52, 52], ![105, 123, 189, 315, 315], 3272493/10^8, 230971055/10^8⟩
theorem cell4903_ok : cell4903.linearCheck = true ∨ cell4903.check = true :=
  Or.inr (by decide +kernel)

def cell4904 : QuadraticCell :=
  ⟨96, ![17, 20, 31, 52, 53], ![105, 123, 189, 315, 321], 3272493/10^8, 224427245/10^8⟩
theorem cell4904_ok : cell4904.linearCheck = true ∨ cell4904.check = true :=
  Or.inl (by decide +kernel)

def cell4905 : QuadraticCell :=
  ⟨96, ![17, 20, 31, 53, 53], ![105, 123, 189, 321, 321], 3272493/10^8, 217883435/10^8⟩
theorem cell4905_ok : cell4905.linearCheck = true ∨ cell4905.check = true :=
  Or.inl (by decide +kernel)

def cell4906 : QuadraticCell :=
  ⟨96, ![17, 20, 32, 52, 52], ![105, 123, 195, 315, 315], 3272493/10^8, 229793104/10^8⟩
theorem cell4906_ok : cell4906.linearCheck = true ∨ cell4906.check = true :=
  Or.inr (by decide +kernel)

def cell4907 : QuadraticCell :=
  ⟨96, ![17, 20, 32, 52, 53], ![105, 123, 195, 315, 321], 3272493/10^8, 223252186/10^8⟩
theorem cell4907_ok : cell4907.linearCheck = true ∨ cell4907.check = true :=
  Or.inl (by decide +kernel)

def cell4908 : QuadraticCell :=
  ⟨96, ![17, 20, 32, 53, 53], ![105, 123, 195, 321, 321], 3272493/10^8, 216711444/10^8⟩
theorem cell4908_ok : cell4908.linearCheck = true ∨ cell4908.check = true :=
  Or.inl (by decide +kernel)

def cell4909 : QuadraticCell :=
  ⟨96, ![17, 20, 33, 52, 52], ![105, 123, 201, 315, 315], 3272493/10^8, 228374399/10^8⟩
theorem cell4909_ok : cell4909.linearCheck = true ∨ cell4909.check = true :=
  Or.inl (by decide +kernel)

def cell4910 : QuadraticCell :=
  ⟨96, ![17, 20, 33, 52, 53], ![105, 123, 201, 315, 321], 3272493/10^8, 221841611/10^8⟩
theorem cell4910_ok : cell4910.linearCheck = true ∨ cell4910.check = true :=
  Or.inl (by decide +kernel)

def cell4911 : QuadraticCell :=
  ⟨96, ![17, 20, 33, 53, 53], ![105, 123, 201, 321, 321], 3272493/10^8, 215309493/10^8⟩
theorem cell4911_ok : cell4911.linearCheck = true ∨ cell4911.check = true :=
  Or.inl (by decide +kernel)

def cell4912 : QuadraticCell :=
  ⟨96, ![17, 21, 30, 52, 53], ![105, 129, 183, 315, 321], 3272493/10^8, 228553600/10^8⟩
theorem cell4912_ok : cell4912.linearCheck = true ∨ cell4912.check = true :=
  Or.inl (by decide +kernel)

def cell4913 : QuadraticCell :=
  ⟨96, ![17, 21, 30, 53, 53], ![105, 129, 183, 321, 321], 3272493/10^8, 222009800/10^8⟩
theorem cell4913_ok : cell4913.linearCheck = true ∨ cell4913.check = true :=
  Or.inl (by decide +kernel)

def cell4914 : QuadraticCell :=
  ⟨96, ![17, 21, 31, 52, 53], ![105, 129, 189, 315, 321], 3272493/10^8, 227777709/10^8⟩
theorem cell4914_ok : cell4914.linearCheck = true ∨ cell4914.check = true :=
  Or.inl (by decide +kernel)

def cell4915 : QuadraticCell :=
  ⟨96, ![17, 21, 31, 53, 53], ![105, 129, 189, 321, 321], 3272493/10^8, 221236223/10^8⟩
theorem cell4915_ok : cell4915.linearCheck = true ∨ cell4915.check = true :=
  Or.inl (by decide +kernel)

def cell4916 : QuadraticCell :=
  ⟨96, ![17, 21, 32, 52, 53], ![105, 129, 195, 315, 321], 3272493/10^8, 226762045/10^8⟩
theorem cell4916_ok : cell4916.linearCheck = true ∨ cell4916.check = true :=
  Or.inl (by decide +kernel)

def cell4917 : QuadraticCell :=
  ⟨96, ![17, 21, 32, 53, 53], ![105, 129, 195, 321, 321], 3272493/10^8, 220228324/10^8⟩
theorem cell4917_ok : cell4917.linearCheck = true ∨ cell4917.check = true :=
  Or.inl (by decide +kernel)

def cell4918 : QuadraticCell :=
  ⟨96, ![17, 21, 33, 52, 52], ![105, 129, 201, 315, 315], 3272493/10^8, 232029595/10^8⟩
theorem cell4918_ok : cell4918.linearCheck = true ∨ cell4918.check = true :=
  Or.inr (by decide +kernel)

def cell4919 : QuadraticCell :=
  ⟨96, ![17, 21, 33, 52, 53], ![105, 129, 201, 315, 321], 3272493/10^8, 225507751/10^8⟩
theorem cell4919_ok : cell4919.linearCheck = true ∨ cell4919.check = true :=
  Or.inl (by decide +kernel)

def cell4920 : QuadraticCell :=
  ⟨96, ![17, 21, 33, 53, 53], ![105, 129, 201, 321, 321], 3272493/10^8, 218987218/10^8⟩
theorem cell4920_ok : cell4920.linearCheck = true ∨ cell4920.check = true :=
  Or.inl (by decide +kernel)

def cell4921 : QuadraticCell :=
  ⟨96, ![18, 18, 26, 50, 50], ![111, 111, 159, 303, 303], 3272493/10^8, 256919007/10^8⟩
theorem cell4921_ok : cell4921.linearCheck = true ∨ cell4921.check = true :=
  Or.inr (by decide +kernel)

def cell4922 : QuadraticCell :=
  ⟨96, ![18, 18, 26, 52, 52], ![111, 111, 159, 315, 315], 3272493/10^8, 230810601/10^8⟩
theorem cell4922_ok : cell4922.linearCheck = true ∨ cell4922.check = true :=
  Or.inr (by decide +kernel)

def cell4923 : QuadraticCell :=
  ⟨96, ![18, 18, 26, 52, 53], ![111, 111, 159, 315, 321], 3272493/10^8, 224358512/10^8⟩
theorem cell4923_ok : cell4923.linearCheck = true ∨ cell4923.check = true :=
  Or.inl (by decide +kernel)

def cell4924 : QuadraticCell :=
  ⟨96, ![18, 18, 26, 53, 53], ![111, 111, 159, 321, 321], 3272493/10^8, 217911894/10^8⟩
theorem cell4924_ok : cell4924.linearCheck = true ∨ cell4924.check = true :=
  Or.inl (by decide +kernel)

def cell4925 : QuadraticCell :=
  ⟨96, ![18, 18, 27, 50, 50], ![111, 111, 165, 303, 303], 3272493/10^8, 256822222/10^8⟩
theorem cell4925_ok : cell4925.linearCheck = true ∨ cell4925.check = true :=
  Or.inr (by decide +kernel)

def cell4926 : QuadraticCell :=
  ⟨96, ![18, 18, 27, 52, 52], ![111, 111, 165, 315, 315], 3272493/10^8, 230678583/10^8⟩
theorem cell4926_ok : cell4926.linearCheck = true ∨ cell4926.check = true :=
  Or.inr (by decide +kernel)

def cell4927 : QuadraticCell :=
  ⟨96, ![18, 18, 27, 52, 53], ![111, 111, 165, 315, 321], 3272493/10^8, 224197766/10^8⟩
theorem cell4927_ok : cell4927.linearCheck = true ∨ cell4927.check = true :=
  Or.inl (by decide +kernel)

def cell4928 : QuadraticCell :=
  ⟨96, ![18, 18, 27, 53, 53], ![111, 111, 165, 321, 321], 3272493/10^8, 217720719/10^8⟩
theorem cell4928_ok : cell4928.linearCheck = true ∨ cell4928.check = true :=
  Or.inl (by decide +kernel)

def cell4929 : QuadraticCell :=
  ⟨96, ![18, 18, 28, 48, 50], ![111, 111, 171, 291, 303], 3272493/10^8, 269452685/10^8⟩
theorem cell4929_ok : cell4929.linearCheck = true ∨ cell4929.check = true :=
  Or.inl (by decide +kernel)

def cell4930 : QuadraticCell :=
  ⟨96, ![18, 18, 28, 48, 51], ![111, 111, 171, 291, 309], 3272493/10^8, 262909898/10^8⟩
theorem cell4930_ok : cell4930.linearCheck = true ∨ cell4930.check = true :=
  Or.inl (by decide +kernel)

def cell4931 : QuadraticCell :=
  ⟨96, ![18, 18, 28, 49, 50], ![111, 111, 171, 297, 303], 3272493/10^8, 262982591/10^8⟩
theorem cell4931_ok : cell4931.linearCheck = true ∨ cell4931.check = true :=
  Or.inl (by decide +kernel)

def cell4932 : QuadraticCell :=
  ⟨96, ![18, 18, 28, 49, 51], ![111, 111, 171, 297, 309], 3272493/10^8, 256440282/10^8⟩
theorem cell4932_ok : cell4932.linearCheck = true ∨ cell4932.check = true :=
  Or.inr (by decide +kernel)

def cell4933 : QuadraticCell :=
  ⟨96, ![18, 18, 28, 50, 50], ![111, 111, 171, 303, 303], 3272493/10^8, 256463950/10^8⟩
theorem cell4933_ok : cell4933.linearCheck = true ∨ cell4933.check = true :=
  Or.inr (by decide +kernel)

def cell4934 : QuadraticCell :=
  ⟨96, ![18, 18, 28, 51, 53], ![111, 111, 171, 309, 321], 3272493/10^8, 230336797/10^8⟩
theorem cell4934_ok : cell4934.linearCheck = true ∨ cell4934.check = true :=
  Or.inr (by decide +kernel)

def cell4935 : QuadraticCell :=
  ⟨96, ![18, 18, 28, 52, 52], ![111, 111, 171, 315, 315], 3272493/10^8, 230303962/10^8⟩
theorem cell4935_ok : cell4935.linearCheck = true ∨ cell4935.check = true :=
  Or.inr (by decide +kernel)

def cell4936 : QuadraticCell :=
  ⟨96, ![18, 18, 28, 52, 53], ![111, 111, 171, 315, 321], 3272493/10^8, 223799784/10^8⟩
theorem cell4936_ok : cell4936.linearCheck = true ∨ cell4936.check = true :=
  Or.inl (by decide +kernel)

def cell4937 : QuadraticCell :=
  ⟨96, ![18, 18, 28, 53, 53], ![111, 111, 171, 321, 321], 3272493/10^8, 217297987/10^8⟩
theorem cell4937_ok : cell4937.linearCheck = true ∨ cell4937.check = true :=
  Or.inl (by decide +kernel)

def cell4938 : QuadraticCell :=
  ⟨96, ![18, 18, 29, 48, 50], ![111, 111, 177, 291, 303], 3272493/10^8, 268790981/10^8⟩
theorem cell4938_ok : cell4938.linearCheck = true ∨ cell4938.check = true :=
  Or.inl (by decide +kernel)

def cell4939 : QuadraticCell :=
  ⟨96, ![18, 18, 29, 48, 51], ![111, 111, 177, 291, 309], 3272493/10^8, 262252998/10^8⟩
theorem cell4939_ok : cell4939.linearCheck = true ∨ cell4939.check = true :=
  Or.inl (by decide +kernel)

def cell4940 : QuadraticCell :=
  ⟨96, ![18, 18, 29, 49, 50], ![111, 111, 177, 297, 303], 3272493/10^8, 262346815/10^8⟩
theorem cell4940_ok : cell4940.linearCheck = true ∨ cell4940.check = true :=
  Or.inl (by decide +kernel)

def cell4941 : QuadraticCell :=
  ⟨96, ![18, 18, 29, 51, 53], ![111, 111, 177, 309, 321], 3272493/10^8, 229707891/10^8⟩
theorem cell4941_ok : cell4941.linearCheck = true ∨ cell4941.check = true :=
  Or.inr (by decide +kernel)

def cell4942 : QuadraticCell :=
  ⟨96, ![18, 18, 29, 52, 52], ![111, 111, 177, 315, 315], 3272493/10^8, 229687159/10^8⟩
theorem cell4942_ok : cell4942.linearCheck = true ∨ cell4942.check = true :=
  Or.inr (by decide +kernel)

def cell4943 : QuadraticCell :=
  ⟨96, ![18, 18, 29, 52, 53], ![111, 111, 177, 315, 321], 3272493/10^8, 223165006/10^8⟩
theorem cell4943_ok : cell4943.linearCheck = true ∨ cell4943.check = true :=
  Or.inl (by decide +kernel)

def cell4944 : QuadraticCell :=
  ⟨96, ![18, 18, 29, 53, 53], ![111, 111, 177, 321, 321], 3272493/10^8, 216644159/10^8⟩
theorem cell4944_ok : cell4944.linearCheck = true ∨ cell4944.check = true :=
  Or.inl (by decide +kernel)

def cell4945 : QuadraticCell :=
  ⟨96, ![18, 18, 30, 48, 50], ![111, 111, 183, 291, 303], 3272493/10^8, 267861129/10^8⟩
theorem cell4945_ok : cell4945.linearCheck = true ∨ cell4945.check = true :=
  Or.inl (by decide +kernel)

def cell4946 : QuadraticCell :=
  ⟨96, ![18, 18, 30, 48, 51], ![111, 111, 183, 291, 309], 3272493/10^8, 261331850/10^8⟩
theorem cell4946_ok : cell4946.linearCheck = true ∨ cell4946.check = true :=
  Or.inl (by decide +kernel)

def cell4947 : QuadraticCell :=
  ⟨96, ![18, 18, 30, 49, 50], ![111, 111, 183, 297, 303], 3272493/10^8, 261446692/10^8⟩
theorem cell4947_ok : cell4947.linearCheck = true ∨ cell4947.check = true :=
  Or.inl (by decide +kernel)

def cell4948 : QuadraticCell :=
  ⟨96, ![18, 18, 30, 50, 54], ![111, 111, 183, 303, 327], 3272493/10^8, 228868119/10^8⟩
theorem cell4948_ok : cell4948.linearCheck = true ∨ cell4948.check = true :=
  Or.inr (by decide +kernel)

def cell4949 : QuadraticCell :=
  ⟨96, ![18, 18, 30, 50, 55], ![111, 111, 183, 303, 333], 3272493/10^8, 222445880/10^8⟩
theorem cell4949_ok : cell4949.linearCheck = true ∨ cell4949.check = true :=
  Or.inl (by decide +kernel)

def cell4950 : QuadraticCell :=
  ⟨96, ![18, 18, 30, 51, 53], ![111, 111, 183, 309, 321], 3272493/10^8, 228837495/10^8⟩
theorem cell4950_ok : cell4950.linearCheck = true ∨ cell4950.check = true :=
  Or.inr (by decide +kernel)

def cell4951 : QuadraticCell :=
  ⟨96, ![18, 18, 30, 51, 54], ![111, 111, 183, 309, 327], 3272493/10^8, 222341513/10^8⟩
theorem cell4951_ok : cell4951.linearCheck = true ∨ cell4951.check = true :=
  Or.inl (by decide +kernel)

def cell4952 : QuadraticCell :=
  ⟨96, ![18, 18, 30, 51, 55], ![111, 111, 183, 309, 333], 3272493/10^8, 215916712/10^8⟩
theorem cell4952_ok : cell4952.linearCheck = true ∨ cell4952.check = true :=
  Or.inl (by decide +kernel)

def cell4953 : QuadraticCell :=
  ⟨96, ![18, 18, 30, 52, 52], ![111, 111, 183, 315, 315], 3272493/10^8, 228828872/10^8⟩
theorem cell4953_ok : cell4953.linearCheck = true ∨ cell4953.check = true :=
  Or.inr (by decide +kernel)

def cell4954 : QuadraticCell :=
  ⟨96, ![18, 18, 30, 52, 53], ![111, 111, 183, 315, 321], 3272493/10^8, 222294135/10^8⟩
theorem cell4954_ok : cell4954.linearCheck = true ∨ cell4954.check = true :=
  Or.inl (by decide +kernel)

def cell4955 : QuadraticCell :=
  ⟨96, ![18, 18, 30, 53, 53], ![111, 111, 183, 321, 321], 3272493/10^8, 215759949/10^8⟩
theorem cell4955_ok : cell4955.linearCheck = true ∨ cell4955.check = true :=
  Or.inl (by decide +kernel)

def cell4956 : QuadraticCell :=
  ⟨96, ![18, 18, 31, 48, 50], ![111, 111, 189, 291, 303], 3272493/10^8, 266664330/10^8⟩
theorem cell4956_ok : cell4956.linearCheck = true ∨ cell4956.check = true :=
  Or.inl (by decide +kernel)

def cell4957 : QuadraticCell :=
  ⟨96, ![18, 18, 31, 48, 51], ![111, 111, 189, 291, 309], 3272493/10^8, 260147617/10^8⟩
theorem cell4957_ok : cell4957.linearCheck = true ∨ cell4957.check = true :=
  Or.inr (by decide +kernel)

def cell4958 : QuadraticCell :=
  ⟨96, ![18, 18, 31, 49, 50], ![111, 111, 189, 297, 303], 3272493/10^8, 260283361/10^8⟩
theorem cell4958_ok : cell4958.linearCheck = true ∨ cell4958.check = true :=
  Or.inr (by decide +kernel)

def cell4959 : QuadraticCell :=
  ⟨96, ![18, 18, 31, 50, 54], ![111, 111, 189, 303, 327], 3272493/10^8, 227721001/10^8⟩
theorem cell4959_ok : cell4959.linearCheck = true ∨ cell4959.check = true :=
  Or.inl (by decide +kernel)

def cell4960 : QuadraticCell :=
  ⟨96, ![18, 18, 31, 50, 55], ![111, 111, 189, 303, 333], 3272493/10^8, 221265469/10^8⟩
theorem cell4960_ok : cell4960.linearCheck = true ∨ cell4960.check = true :=
  Or.inl (by decide +kernel)

def cell4961 : QuadraticCell :=
  ⟨96, ![18, 18, 31, 51, 53], ![111, 111, 189, 309, 321], 3272493/10^8, 227726595/10^8⟩
theorem cell4961_ok : cell4961.linearCheck = true ∨ cell4961.check = true :=
  Or.inl (by decide +kernel)

def cell4962 : QuadraticCell :=
  ⟨96, ![18, 18, 31, 51, 54], ![111, 111, 189, 309, 327], 3272493/10^8, 221210652/10^8⟩
theorem cell4962_ok : cell4962.linearCheck = true ∨ cell4962.check = true :=
  Or.inl (by decide +kernel)

def cell4963 : QuadraticCell :=
  ⟨96, ![18, 18, 31, 51, 55], ![111, 111, 189, 309, 333], 3272493/10^8, 214752022/10^8⟩
theorem cell4963_ok : cell4963.linearCheck = true ∨ cell4963.check = true :=
  Or.inl (by decide +kernel)

def cell4964 : QuadraticCell :=
  ⟨96, ![18, 18, 31, 52, 52], ![111, 111, 189, 315, 315], 3272493/10^8, 227730071/10^8⟩
theorem cell4964_ok : cell4964.linearCheck = true ∨ cell4964.check = true :=
  Or.inl (by decide +kernel)

def cell4965 : QuadraticCell :=
  ⟨96, ![18, 18, 31, 52, 53], ![111, 111, 189, 315, 321], 3272493/10^8, 221188141/10^8⟩
theorem cell4965_ok : cell4965.linearCheck = true ∨ cell4965.check = true :=
  Or.inl (by decide +kernel)

def cell4966 : QuadraticCell :=
  ⟨96, ![18, 18, 31, 53, 53], ![111, 111, 189, 321, 321], 3272493/10^8, 214646326/10^8⟩
theorem cell4966_ok : cell4966.linearCheck = true ∨ cell4966.check = true :=
  Or.inl (by decide +kernel)

def cell4967 : QuadraticCell :=
  ⟨96, ![18, 18, 32, 50, 53], ![111, 111, 195, 303, 321], 3272493/10^8, 232863620/10^8⟩
theorem cell4967_ok : cell4967.linearCheck = true ∨ cell4967.check = true :=
  Or.inr (by decide +kernel)

def cell4968 : QuadraticCell :=
  ⟨96, ![18, 18, 32, 51, 52], ![111, 111, 195, 309, 315], 3272493/10^8, 232920240/10^8⟩
theorem cell4968_ok : cell4968.linearCheck = true ∨ cell4968.check = true :=
  Or.inr (by decide +kernel)

def cell4969 : QuadraticCell :=
  ⟨96, ![18, 18, 32, 51, 53], ![111, 111, 195, 309, 321], 3272493/10^8, 226376446/10^8⟩
theorem cell4969_ok : cell4969.linearCheck = true ∨ cell4969.check = true :=
  Or.inl (by decide +kernel)

def cell4970 : QuadraticCell :=
  ⟨96, ![18, 18, 32, 52, 52], ![111, 111, 195, 315, 315], 3272493/10^8, 226391997/10^8⟩
theorem cell4970_ok : cell4970.linearCheck = true ∨ cell4970.check = true :=
  Or.inl (by decide +kernel)

def cell4971 : QuadraticCell :=
  ⟨96, ![18, 18, 32, 52, 53], ![111, 111, 195, 315, 321], 3272493/10^8, 219848250/10^8⟩
theorem cell4971_ok : cell4971.linearCheck = true ∨ cell4971.check = true :=
  Or.inl (by decide +kernel)

def cell4972 : QuadraticCell :=
  ⟨96, ![18, 18, 32, 53, 53], ![111, 111, 195, 321, 321], 3272493/10^8, 213304508/10^8⟩
theorem cell4972_ok : cell4972.linearCheck = true ∨ cell4972.check = true :=
  Or.inl (by decide +kernel)

def cell4973 : QuadraticCell :=
  ⟨96, ![18, 18, 33, 50, 53], ![111, 111, 201, 303, 321], 3272493/10^8, 231249433/10^8⟩
theorem cell4973_ok : cell4973.linearCheck = true ∨ cell4973.check = true :=
  Or.inr (by decide +kernel)

def cell4974 : QuadraticCell :=
  ⟨96, ![18, 18, 33, 51, 52], ![111, 111, 201, 309, 315], 3272493/10^8, 231329378/10^8⟩
theorem cell4974_ok : cell4974.linearCheck = true ∨ cell4974.check = true :=
  Or.inr (by decide +kernel)

def cell4975 : QuadraticCell :=
  ⟨96, ![18, 18, 33, 51, 53], ![111, 111, 201, 309, 321], 3272493/10^8, 224788577/10^8⟩
theorem cell4975_ok : cell4975.linearCheck = true ∨ cell4975.check = true :=
  Or.inl (by decide +kernel)

def cell4976 : QuadraticCell :=
  ⟨96, ![18, 18, 33, 52, 52], ![111, 111, 201, 315, 315], 3272493/10^8, 224816166/10^8⟩
theorem cell4976_ok : cell4976.linearCheck = true ∨ cell4976.check = true :=
  Or.inl (by decide +kernel)

def cell4977 : QuadraticCell :=
  ⟨96, ![18, 18, 33, 52, 53], ![111, 111, 201, 315, 321], 3272493/10^8, 218275952/10^8⟩
theorem cell4977_ok : cell4977.linearCheck = true ∨ cell4977.check = true :=
  Or.inl (by decide +kernel)

def cell4978 : QuadraticCell :=
  ⟨96, ![18, 18, 33, 53, 53], ![111, 111, 201, 321, 321], 3272493/10^8, 211735961/10^8⟩
theorem cell4978_ok : cell4978.linearCheck = true ∨ cell4978.check = true :=
  Or.inl (by decide +kernel)

def cell4979 : QuadraticCell :=
  ⟨96, ![18, 18, 34, 52, 52], ![111, 111, 207, 315, 315], 3272493/10^8, 223004363/10^8⟩
theorem cell4979_ok : cell4979.linearCheck = true ∨ cell4979.check = true :=
  Or.inl (by decide +kernel)

def cell4980 : QuadraticCell :=
  ⟨96, ![18, 18, 34, 52, 53], ![111, 111, 207, 315, 321], 3272493/10^8, 216472995/10^8⟩
theorem cell4980_ok : cell4980.linearCheck = true ∨ cell4980.check = true :=
  Or.inl (by decide +kernel)

def cell4981 : QuadraticCell :=
  ⟨96, ![18, 18, 34, 53, 53], ![111, 111, 207, 321, 321], 3272493/10^8, 209942403/10^8⟩
theorem cell4981_ok : cell4981.linearCheck = true ∨ cell4981.check = true :=
  Or.inl (by decide +kernel)

def cell4982 : QuadraticCell :=
  ⟨96, ![18, 18, 35, 52, 52], ![111, 111, 213, 315, 315], 3272493/10^8, 220958647/10^8⟩
theorem cell4982_ok : cell4982.linearCheck = true ∨ cell4982.check = true :=
  Or.inl (by decide +kernel)

def cell4983 : QuadraticCell :=
  ⟨96, ![18, 18, 35, 52, 53], ![111, 111, 213, 315, 321], 3272493/10^8, 214441390/10^8⟩
theorem cell4983_ok : cell4983.linearCheck = true ∨ cell4983.check = true :=
  Or.inl (by decide +kernel)

def cell4984 : QuadraticCell :=
  ⟨96, ![18, 18, 35, 53, 53], ![111, 111, 213, 321, 321], 3272493/10^8, 207925801/10^8⟩
theorem cell4984_ok : cell4984.linearCheck = true ∨ cell4984.check = true :=
  Or.inl (by decide +kernel)

def cell4985 : QuadraticCell :=
  ⟨96, ![18, 19, 26, 50, 50], ![111, 117, 159, 303, 303], 3272493/10^8, 260097378/10^8⟩
theorem cell4985_ok : cell4985.linearCheck = true ∨ cell4985.check = true :=
  Or.inr (by decide +kernel)

def cell4986 : QuadraticCell :=
  ⟨96, ![18, 19, 26, 52, 52], ![111, 117, 159, 315, 315], 3272493/10^8, 233957259/10^8⟩
theorem cell4986_ok : cell4986.linearCheck = true ∨ cell4986.check = true :=
  Or.inr (by decide +kernel)

def cell4987 : QuadraticCell :=
  ⟨96, ![18, 19, 26, 52, 53], ![111, 117, 159, 315, 321], 3272493/10^8, 227479826/10^8⟩
theorem cell4987_ok : cell4987.linearCheck = true ∨ cell4987.check = true :=
  Or.inl (by decide +kernel)

def cell4988 : QuadraticCell :=
  ⟨96, ![18, 19, 26, 53, 53], ![111, 117, 159, 321, 321], 3272493/10^8, 221006305/10^8⟩
theorem cell4988_ok : cell4988.linearCheck = true ∨ cell4988.check = true :=
  Or.inl (by decide +kernel)

def cell4989 : QuadraticCell :=
  ⟨96, ![18, 19, 27, 50, 50], ![111, 117, 165, 303, 303], 3272493/10^8, 260144370/10^8⟩
theorem cell4989_ok : cell4989.linearCheck = true ∨ cell4989.check = true :=
  Or.inr (by decide +kernel)

def cell4990 : QuadraticCell :=
  ⟨96, ![18, 19, 27, 52, 52], ![111, 117, 165, 315, 315], 3272493/10^8, 233985562/10^8⟩
theorem cell4990_ok : cell4990.linearCheck = true ∨ cell4990.check = true :=
  Or.inr (by decide +kernel)

def cell4991 : QuadraticCell :=
  ⟨96, ![18, 19, 27, 52, 53], ![111, 117, 165, 315, 321], 3272493/10^8, 227484367/10^8⟩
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
end Profiles96_4608_4992
end QatlibOpenQuestions.MUB6.TaoPhaseGrid

#print axioms QatlibOpenQuestions.MUB6.TaoPhaseGrid.Profiles96_4608_4992.all_physical
