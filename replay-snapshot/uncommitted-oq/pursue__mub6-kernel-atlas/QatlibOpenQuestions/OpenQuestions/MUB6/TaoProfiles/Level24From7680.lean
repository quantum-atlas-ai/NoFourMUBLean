module

public import QatlibOpenQuestions.OpenQuestions.MUB6.TaoLinearCells
import Lean.Util.CollectAxioms

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace QatlibOpenQuestions.MUB6.TaoPhaseGrid
namespace Profiles24_7680_8064

def cell7680 : QuadraticCell :=
  ⟨24, ![3, 4, 8, 13, 14], ![84, 108, 204, 324, 348], 13089970/10^8, 155554292/10^8⟩
theorem cell7680_ok : cell7680.linearCheck = true ∨ cell7680.check = true :=
  Or.inl (by decide +kernel)

def cell7681 : QuadraticCell :=
  ⟨24, ![3, 4, 8, 13, 15], ![84, 108, 204, 324, 372], 13089970/10^8, 134294806/10^8⟩
theorem cell7681_ok : cell7681.linearCheck = true ∨ cell7681.check = true :=
  Or.inl (by decide +kernel)

def cell7682 : QuadraticCell :=
  ⟨24, ![3, 4, 8, 13, 20], ![84, 108, 204, 324, 492], 13089970/10^8, 170901081/10^8⟩
theorem cell7682_ok : cell7682.linearCheck = true ∨ cell7682.check = true :=
  Or.inl (by decide +kernel)

def cell7683 : QuadraticCell :=
  ⟨24, ![3, 4, 8, 14, 20], ![84, 108, 204, 348, 492], 13089970/10^8, 163221697/10^8⟩
theorem cell7683_ok : cell7683.linearCheck = true ∨ cell7683.check = true :=
  Or.inl (by decide +kernel)

def cell7684 : QuadraticCell :=
  ⟨24, ![3, 4, 8, 15, 20], ![84, 108, 204, 372, 492], 13089970/10^8, 166293923/10^8⟩
theorem cell7684_ok : cell7684.linearCheck = true ∨ cell7684.check = true :=
  Or.inl (by decide +kernel)

def cell7685 : QuadraticCell :=
  ⟨24, ![3, 4, 8, 16, 18], ![84, 108, 204, 396, 444], 13089970/10^8, 127766432/10^8⟩
theorem cell7685_ok : cell7685.linearCheck = true ∨ cell7685.check = true :=
  Or.inl (by decide +kernel)

def cell7686 : QuadraticCell :=
  ⟨24, ![3, 4, 8, 16, 19], ![84, 108, 204, 396, 468], 13089970/10^8, 153334709/10^8⟩
theorem cell7686_ok : cell7686.linearCheck = true ∨ cell7686.check = true :=
  Or.inl (by decide +kernel)

def cell7687 : QuadraticCell :=
  ⟨24, ![3, 4, 8, 16, 20], ![84, 108, 204, 396, 492], 13089970/10^8, 179374549/10^8⟩
theorem cell7687_ok : cell7687.linearCheck = true ∨ cell7687.check = true :=
  Or.inl (by decide +kernel)

def cell7688 : QuadraticCell :=
  ⟨24, ![3, 4, 8, 17, 18], ![84, 108, 204, 420, 444], 13089970/10^8, 147995847/10^8⟩
theorem cell7688_ok : cell7688.linearCheck = true ∨ cell7688.check = true :=
  Or.inl (by decide +kernel)

def cell7689 : QuadraticCell :=
  ⟨24, ![3, 4, 8, 17, 19], ![84, 108, 204, 420, 468], 13089970/10^8, 173983926/10^8⟩
theorem cell7689_ok : cell7689.linearCheck = true ∨ cell7689.check = true :=
  Or.inl (by decide +kernel)

def cell7690 : QuadraticCell :=
  ⟨24, ![3, 4, 8, 18, 18], ![84, 108, 204, 444, 444], 13089970/10^8, 172636352/10^8⟩
theorem cell7690_ok : cell7690.linearCheck = true ∨ cell7690.check = true :=
  Or.inl (by decide +kernel)

def cell7691 : QuadraticCell :=
  ⟨24, ![3, 4, 9, 9, 17], ![84, 108, 228, 228, 420], 13089970/10^8, 196256194/10^8⟩
theorem cell7691_ok : cell7691.linearCheck = true ∨ cell7691.check = true :=
  Or.inr (by decide +kernel)

def cell7692 : QuadraticCell :=
  ⟨24, ![3, 4, 9, 10, 16], ![84, 108, 228, 252, 396], 13089970/10^8, 178809135/10^8⟩
theorem cell7692_ok : cell7692.linearCheck = true ∨ cell7692.check = true :=
  Or.inl (by decide +kernel)

def cell7693 : QuadraticCell :=
  ⟨24, ![3, 4, 9, 10, 17], ![84, 108, 228, 252, 420], 13089970/10^8, 172323369/10^8⟩
theorem cell7693_ok : cell7693.linearCheck = true ∨ cell7693.check = true :=
  Or.inl (by decide +kernel)

def cell7694 : QuadraticCell :=
  ⟨24, ![3, 4, 9, 10, 18], ![84, 108, 228, 252, 444], 13089970/10^8, 176428505/10^8⟩
theorem cell7694_ok : cell7694.linearCheck = true ∨ cell7694.check = true :=
  Or.inl (by decide +kernel)

def cell7695 : QuadraticCell :=
  ⟨24, ![3, 4, 9, 10, 19], ![84, 108, 228, 252, 468], 13089970/10^8, 190184548/10^8⟩
theorem cell7695_ok : cell7695.linearCheck = true ∨ cell7695.check = true :=
  Or.inr (by decide +kernel)

def cell7696 : QuadraticCell :=
  ⟨24, ![3, 4, 9, 11, 15], ![84, 108, 228, 276, 372], 13089970/10^8, 171108775/10^8⟩
theorem cell7696_ok : cell7696.linearCheck = true ∨ cell7696.check = true :=
  Or.inl (by decide +kernel)

def cell7697 : QuadraticCell :=
  ⟨24, ![3, 4, 9, 11, 16], ![84, 108, 228, 276, 396], 13089970/10^8, 154271750/10^8⟩
theorem cell7697_ok : cell7697.linearCheck = true ∨ cell7697.check = true :=
  Or.inl (by decide +kernel)

def cell7698 : QuadraticCell :=
  ⟨24, ![3, 4, 9, 11, 17], ![84, 108, 228, 276, 420], 13089970/10^8, 146705179/10^8⟩
theorem cell7698_ok : cell7698.linearCheck = true ∨ cell7698.check = true :=
  Or.inl (by decide +kernel)

def cell7699 : QuadraticCell :=
  ⟨24, ![3, 4, 9, 11, 18], ![84, 108, 228, 276, 444], 13089970/10^8, 150337359/10^8⟩
theorem cell7699_ok : cell7699.linearCheck = true ∨ cell7699.check = true :=
  Or.inl (by decide +kernel)

def cell7700 : QuadraticCell :=
  ⟨24, ![3, 4, 9, 11, 19], ![84, 108, 228, 276, 468], 13089970/10^8, 164204089/10^8⟩
theorem cell7700_ok : cell7700.linearCheck = true ∨ cell7700.check = true :=
  Or.inl (by decide +kernel)

def cell7701 : QuadraticCell :=
  ⟨24, ![3, 4, 9, 11, 20], ![84, 108, 228, 276, 492], 13089970/10^8, 185230001/10^8⟩
theorem cell7701_ok : cell7701.linearCheck = true ∨ cell7701.check = true :=
  Or.inr (by decide +kernel)

def cell7702 : QuadraticCell :=
  ⟨24, ![3, 4, 9, 12, 14], ![84, 108, 228, 300, 348], 13089970/10^8, 169170412/10^8⟩
theorem cell7702_ok : cell7702.linearCheck = true ∨ cell7702.check = true :=
  Or.inl (by decide +kernel)

def cell7703 : QuadraticCell :=
  ⟨24, ![3, 4, 9, 12, 15], ![84, 108, 228, 300, 372], 13089970/10^8, 145863708/10^8⟩
theorem cell7703_ok : cell7703.linearCheck = true ∨ cell7703.check = true :=
  Or.inl (by decide +kernel)

def cell7704 : QuadraticCell :=
  ⟨24, ![3, 4, 9, 12, 20], ![84, 108, 228, 300, 492], 13089970/10^8, 162197910/10^8⟩
theorem cell7704_ok : cell7704.linearCheck = true ∨ cell7704.check = true :=
  Or.inl (by decide +kernel)

def cell7705 : QuadraticCell :=
  ⟨24, ![3, 4, 9, 13, 13], ![84, 108, 228, 324, 324], 13089970/10^8, 169045140/10^8⟩
theorem cell7705_ok : cell7705.linearCheck = true ∨ cell7705.check = true :=
  Or.inl (by decide +kernel)

def cell7706 : QuadraticCell :=
  ⟨24, ![3, 4, 9, 13, 14], ![84, 108, 228, 324, 348], 13089970/10^8, 143196717/10^8⟩
theorem cell7706_ok : cell7706.linearCheck = true ∨ cell7706.check = true :=
  Or.inl (by decide +kernel)

def cell7707 : QuadraticCell :=
  ⟨24, ![3, 4, 9, 13, 15], ![84, 108, 228, 324, 372], 13089970/10^8, 119763336/10^8⟩
theorem cell7707_ok : cell7707.linearCheck = true ∨ cell7707.check = true :=
  Or.inl (by decide +kernel)

def cell7708 : QuadraticCell :=
  ⟨24, ![3, 4, 9, 13, 20], ![84, 108, 228, 324, 492], 13089970/10^8, 144984289/10^8⟩
theorem cell7708_ok : cell7708.linearCheck = true ∨ cell7708.check = true :=
  Or.inl (by decide +kernel)

def cell7709 : QuadraticCell :=
  ⟨24, ![3, 4, 9, 14, 20], ![84, 108, 228, 348, 492], 13089970/10^8, 137139887/10^8⟩
theorem cell7709_ok : cell7709.linearCheck = true ∨ cell7709.check = true :=
  Or.inl (by decide +kernel)

def cell7710 : QuadraticCell :=
  ⟨24, ![3, 4, 9, 15, 20], ![84, 108, 228, 372, 492], 13089970/10^8, 140782438/10^8⟩
theorem cell7710_ok : cell7710.linearCheck = true ∨ cell7710.check = true :=
  Or.inl (by decide +kernel)

def cell7711 : QuadraticCell :=
  ⟨24, ![3, 4, 9, 16, 18], ![84, 108, 228, 396, 444], 13089970/10^8, 103123297/10^8⟩
theorem cell7711_ok : cell7711.linearCheck = true ∨ cell7711.check = true :=
  Or.inl (by decide +kernel)

def cell7712 : QuadraticCell :=
  ⟨24, ![3, 4, 9, 16, 19], ![84, 108, 228, 396, 468], 13089970/10^8, 129001250/10^8⟩
theorem cell7712_ok : cell7712.linearCheck = true ∨ cell7712.check = true :=
  Or.inl (by decide +kernel)

def cell7713 : QuadraticCell :=
  ⟨24, ![3, 4, 9, 16, 20], ![84, 108, 228, 396, 492], 13089970/10^8, 154882191/10^8⟩
theorem cell7713_ok : cell7713.linearCheck = true ∨ cell7713.check = true :=
  Or.inl (by decide +kernel)

def cell7714 : QuadraticCell :=
  ⟨24, ![3, 4, 9, 17, 18], ![84, 108, 228, 420, 444], 13089970/10^8, 124625200/10^8⟩
theorem cell7714_ok : cell7714.linearCheck = true ∨ cell7714.check = true :=
  Or.inl (by decide +kernel)

def cell7715 : QuadraticCell :=
  ⟨24, ![3, 4, 9, 17, 19], ![84, 108, 228, 420, 468], 13089970/10^8, 150727279/10^8⟩
theorem cell7715_ok : cell7715.linearCheck = true ∨ cell7715.check = true :=
  Or.inl (by decide +kernel)

def cell7716 : QuadraticCell :=
  ⟨24, ![3, 4, 9, 17, 20], ![84, 108, 228, 420, 492], 13089970/10^8, 176152339/10^8⟩
theorem cell7716_ok : cell7716.linearCheck = true ∨ cell7716.check = true :=
  Or.inl (by decide +kernel)

def cell7717 : QuadraticCell :=
  ⟨24, ![3, 4, 9, 18, 18], ![84, 108, 228, 444, 444], 13089970/10^8, 149894019/10^8⟩
theorem cell7717_ok : cell7717.linearCheck = true ∨ cell7717.check = true :=
  Or.inl (by decide +kernel)

def cell7718 : QuadraticCell :=
  ⟨24, ![3, 4, 9, 18, 19], ![84, 108, 228, 444, 468], 13089970/10^8, 175988675/10^8⟩
theorem cell7718_ok : cell7718.linearCheck = true ∨ cell7718.check = true :=
  Or.inl (by decide +kernel)

def cell7719 : QuadraticCell :=
  ⟨24, ![3, 4, 10, 10, 15], ![84, 108, 252, 252, 372], 13089970/10^8, 175209838/10^8⟩
theorem cell7719_ok : cell7719.linearCheck = true ∨ cell7719.check = true :=
  Or.inl (by decide +kernel)

def cell7720 : QuadraticCell :=
  ⟨24, ![3, 4, 10, 10, 20], ![84, 108, 252, 252, 492], 13089970/10^8, 184925126/10^8⟩
theorem cell7720_ok : cell7720.linearCheck = true ∨ cell7720.check = true :=
  Or.inr (by decide +kernel)

def cell7721 : QuadraticCell :=
  ⟨24, ![3, 4, 10, 11, 14], ![84, 108, 252, 276, 348], 13089970/10^8, 177320965/10^8⟩
theorem cell7721_ok : cell7721.linearCheck = true ∨ cell7721.check = true :=
  Or.inl (by decide +kernel)

def cell7722 : QuadraticCell :=
  ⟨24, ![3, 4, 10, 11, 15], ![84, 108, 252, 276, 372], 13089970/10^8, 153262247/10^8⟩
theorem cell7722_ok : cell7722.linearCheck = true ∨ cell7722.check = true :=
  Or.inl (by decide +kernel)

def cell7723 : QuadraticCell :=
  ⟨24, ![3, 4, 10, 11, 20], ![84, 108, 252, 276, 492], 13089970/10^8, 159194487/10^8⟩
theorem cell7723_ok : cell7723.linearCheck = true ∨ cell7723.check = true :=
  Or.inl (by decide +kernel)

def cell7724 : QuadraticCell :=
  ⟨24, ![3, 4, 10, 16, 20], ![84, 108, 252, 396, 492], 13089970/10^8, 134905882/10^8⟩
theorem cell7724_ok : cell7724.linearCheck = true ∨ cell7724.check = true :=
  Or.inl (by decide +kernel)

def cell7725 : QuadraticCell :=
  ⟨24, ![3, 4, 10, 17, 20], ![84, 108, 252, 420, 492], 13089970/10^8, 157759273/10^8⟩
theorem cell7725_ok : cell7725.linearCheck = true ∨ cell7725.check = true :=
  Or.inl (by decide +kernel)

def cell7726 : QuadraticCell :=
  ⟨24, ![3, 4, 10, 18, 18], ![84, 108, 252, 444, 444], 13089970/10^8, 133376169/10^8⟩
theorem cell7726_ok : cell7726.linearCheck = true ∨ cell7726.check = true :=
  Or.inl (by decide +kernel)

def cell7727 : QuadraticCell :=
  ⟨24, ![3, 4, 10, 18, 19], ![84, 108, 252, 444, 468], 13089970/10^8, 159151614/10^8⟩
theorem cell7727_ok : cell7727.linearCheck = true ∨ cell7727.check = true :=
  Or.inl (by decide +kernel)

def cell7728 : QuadraticCell :=
  ⟨24, ![3, 4, 10, 18, 20], ![84, 108, 252, 444, 492], 13089970/10^8, 183412568/10^8⟩
theorem cell7728_ok : cell7728.linearCheck = true ∨ cell7728.check = true :=
  Or.inr (by decide +kernel)

def cell7729 : QuadraticCell :=
  ⟨24, ![3, 4, 10, 19, 19], ![84, 108, 252, 468, 468], 13089970/10^8, 185019559/10^8⟩
theorem cell7729_ok : cell7729.linearCheck = true ∨ cell7729.check = true :=
  Or.inr (by decide +kernel)

def cell7730 : QuadraticCell :=
  ⟨24, ![3, 4, 11, 11, 14], ![84, 108, 276, 276, 348], 13089970/10^8, 157844979/10^8⟩
theorem cell7730_ok : cell7730.linearCheck = true ∨ cell7730.check = true :=
  Or.inl (by decide +kernel)

def cell7731 : QuadraticCell :=
  ⟨24, ![3, 4, 11, 11, 15], ![84, 108, 276, 276, 372], 13089970/10^8, 132827378/10^8⟩
theorem cell7731_ok : cell7731.linearCheck = true ∨ cell7731.check = true :=
  Or.inl (by decide +kernel)

def cell7732 : QuadraticCell :=
  ⟨24, ![3, 4, 11, 11, 20], ![84, 108, 276, 276, 492], 13089970/10^8, 133609258/10^8⟩
theorem cell7732_ok : cell7732.linearCheck = true ∨ cell7732.check = true :=
  Or.inl (by decide +kernel)

def cell7733 : QuadraticCell :=
  ⟨24, ![3, 4, 11, 16, 20], ![84, 108, 276, 396, 492], 13089970/10^8, 123300623/10^8⟩
theorem cell7733_ok : cell7733.linearCheck = true ∨ cell7733.check = true :=
  Or.inl (by decide +kernel)

def cell7734 : QuadraticCell :=
  ⟨24, ![3, 4, 11, 17, 20], ![84, 108, 276, 420, 492], 13089970/10^8, 147957545/10^8⟩
theorem cell7734_ok : cell7734.linearCheck = true ∨ cell7734.check = true :=
  Or.inl (by decide +kernel)

def cell7735 : QuadraticCell :=
  ⟨24, ![3, 4, 11, 18, 18], ![84, 108, 276, 444, 444], 13089970/10^8, 126827182/10^8⟩
theorem cell7735_ok : cell7735.linearCheck = true ∨ cell7735.check = true :=
  Or.inl (by decide +kernel)

def cell7736 : QuadraticCell :=
  ⟨24, ![3, 4, 11, 18, 19], ![84, 108, 276, 444, 468], 13089970/10^8, 151471728/10^8⟩
theorem cell7736_ok : cell7736.linearCheck = true ∨ cell7736.check = true :=
  Or.inl (by decide +kernel)

def cell7737 : QuadraticCell :=
  ⟨24, ![3, 4, 11, 18, 20], ![84, 108, 276, 444, 492], 13089970/10^8, 174042682/10^8⟩
theorem cell7737_ok : cell7737.linearCheck = true ∨ cell7737.check = true :=
  Or.inl (by decide +kernel)

def cell7738 : QuadraticCell :=
  ⟨24, ![3, 4, 11, 19, 19], ![84, 108, 276, 468, 468], 13089970/10^8, 176536687/10^8⟩
theorem cell7738_ok : cell7738.linearCheck = true ∨ cell7738.check = true :=
  Or.inl (by decide +kernel)

def cell7739 : QuadraticCell :=
  ⟨24, ![3, 4, 12, 16, 20], ![84, 108, 300, 396, 492], 13089970/10^8, 123300623/10^8⟩
theorem cell7739_ok : cell7739.linearCheck = true ∨ cell7739.check = true :=
  Or.inl (by decide +kernel)

def cell7740 : QuadraticCell :=
  ⟨24, ![3, 4, 12, 17, 20], ![84, 108, 300, 420, 492], 13089970/10^8, 149144886/10^8⟩
theorem cell7740_ok : cell7740.linearCheck = true ∨ cell7740.check = true :=
  Or.inl (by decide +kernel)

def cell7741 : QuadraticCell :=
  ⟨24, ![3, 4, 12, 18, 18], ![84, 108, 300, 444, 444], 13089970/10^8, 132182227/10^8⟩
theorem cell7741_ok : cell7741.linearCheck = true ∨ cell7741.check = true :=
  Or.inl (by decide +kernel)

def cell7742 : QuadraticCell :=
  ⟨24, ![3, 4, 12, 18, 19], ![84, 108, 300, 444, 468], 13089970/10^8, 154848086/10^8⟩
theorem cell7742_ok : cell7742.linearCheck = true ∨ cell7742.check = true :=
  Or.inl (by decide +kernel)

def cell7743 : QuadraticCell :=
  ⟨24, ![3, 4, 12, 18, 20], ![84, 108, 300, 444, 492], 13089970/10^8, 175053183/10^8⟩
theorem cell7743_ok : cell7743.linearCheck = true ∨ cell7743.check = true :=
  Or.inl (by decide +kernel)

def cell7744 : QuadraticCell :=
  ⟨24, ![3, 4, 12, 19, 19], ![84, 108, 300, 468, 468], 13089970/10^8, 178456396/10^8⟩
theorem cell7744_ok : cell7744.linearCheck = true ∨ cell7744.check = true :=
  Or.inl (by decide +kernel)

def cell7745 : QuadraticCell :=
  ⟨24, ![3, 4, 13, 16, 20], ![84, 108, 324, 396, 492], 13089970/10^8, 134905882/10^8⟩
theorem cell7745_ok : cell7745.linearCheck = true ∨ cell7745.check = true :=
  Or.inl (by decide +kernel)

def cell7746 : QuadraticCell :=
  ⟨24, ![3, 4, 13, 17, 20], ![84, 108, 324, 420, 492], 13089970/10^8, 161003831/10^8⟩
theorem cell7746_ok : cell7746.linearCheck = true ∨ cell7746.check = true :=
  Or.inl (by decide +kernel)

def cell7747 : QuadraticCell :=
  ⟨24, ![3, 4, 13, 18, 18], ![84, 108, 324, 444, 444], 13089970/10^8, 147836739/10^8⟩
theorem cell7747_ok : cell7747.linearCheck = true ∨ cell7747.check = true :=
  Or.inl (by decide +kernel)

def cell7748 : QuadraticCell :=
  ⟨24, ![3, 4, 13, 18, 19], ![84, 108, 324, 444, 468], 13089970/10^8, 168408699/10^8⟩
theorem cell7748_ok : cell7748.linearCheck = true ∨ cell7748.check = true :=
  Or.inl (by decide +kernel)

def cell7749 : QuadraticCell :=
  ⟨24, ![3, 4, 14, 14, 20], ![84, 108, 348, 348, 492], 13089970/10^8, 105518144/10^8⟩
theorem cell7749_ok : cell7749.linearCheck = true ∨ cell7749.check = true :=
  Or.inl (by decide +kernel)

def cell7750 : QuadraticCell :=
  ⟨24, ![3, 4, 14, 15, 20], ![84, 108, 348, 372, 492], 13089970/10^8, 129001250/10^8⟩
theorem cell7750_ok : cell7750.linearCheck = true ∨ cell7750.check = true :=
  Or.inl (by decide +kernel)

def cell7751 : QuadraticCell :=
  ⟨24, ![3, 4, 14, 16, 18], ![84, 108, 348, 396, 444], 13089970/10^8, 124330341/10^8⟩
theorem cell7751_ok : cell7751.linearCheck = true ∨ cell7751.check = true :=
  Or.inl (by decide +kernel)

def cell7752 : QuadraticCell :=
  ⟨24, ![3, 4, 14, 16, 19], ![84, 108, 348, 396, 468], 13089970/10^8, 140782438/10^8⟩
theorem cell7752_ok : cell7752.linearCheck = true ∨ cell7752.check = true :=
  Or.inl (by decide +kernel)

def cell7753 : QuadraticCell :=
  ⟨24, ![3, 4, 14, 16, 20], ![84, 108, 348, 396, 492], 13089970/10^8, 154882191/10^8⟩
theorem cell7753_ok : cell7753.linearCheck = true ∨ cell7753.check = true :=
  Or.inl (by decide +kernel)

def cell7754 : QuadraticCell :=
  ⟨24, ![3, 4, 14, 17, 18], ![84, 108, 348, 420, 444], 13089970/10^8, 148325002/10^8⟩
theorem cell7754_ok : cell7754.linearCheck = true ∨ cell7754.check = true :=
  Or.inl (by decide +kernel)

def cell7755 : QuadraticCell :=
  ⟨24, ![3, 4, 14, 17, 19], ![84, 108, 348, 420, 468], 13089970/10^8, 165958825/10^8⟩
theorem cell7755_ok : cell7755.linearCheck = true ∨ cell7755.check = true :=
  Or.inl (by decide +kernel)

def cell7756 : QuadraticCell :=
  ⟨24, ![3, 4, 14, 17, 20], ![84, 108, 348, 420, 492], 13089970/10^8, 180761979/10^8⟩
theorem cell7756_ok : cell7756.linearCheck = true ∨ cell7756.check = true :=
  Or.inr (by decide +kernel)

def cell7757 : QuadraticCell :=
  ⟨24, ![3, 4, 14, 18, 18], ![84, 108, 348, 444, 444], 13089970/10^8, 170109032/10^8⟩
theorem cell7757_ok : cell7757.linearCheck = true ∨ cell7757.check = true :=
  Or.inl (by decide +kernel)

def cell7758 : QuadraticCell :=
  ⟨24, ![3, 4, 15, 15, 20], ![84, 108, 372, 372, 492], 13089970/10^8, 153334709/10^8⟩
theorem cell7758_ok : cell7758.linearCheck = true ∨ cell7758.check = true :=
  Or.inl (by decide +kernel)

def cell7759 : QuadraticCell :=
  ⟨24, ![3, 4, 15, 16, 18], ![84, 108, 372, 396, 444], 13089970/10^8, 150367962/10^8⟩
theorem cell7759_ok : cell7759.linearCheck = true ∨ cell7759.check = true :=
  Or.inl (by decide +kernel)

def cell7760 : QuadraticCell :=
  ⟨24, ![3, 4, 15, 16, 19], ![84, 108, 372, 396, 468], 13089970/10^8, 166293923/10^8⟩
theorem cell7760_ok : cell7760.linearCheck = true ∨ cell7760.check = true :=
  Or.inl (by decide +kernel)

def cell7761 : QuadraticCell :=
  ⟨24, ![3, 4, 15, 16, 20], ![84, 108, 372, 396, 492], 13089970/10^8, 179374549/10^8⟩
theorem cell7761_ok : cell7761.linearCheck = true ∨ cell7761.check = true :=
  Or.inl (by decide +kernel)

def cell7762 : QuadraticCell :=
  ⟨24, ![3, 4, 15, 17, 18], ![84, 108, 372, 420, 444], 13089970/10^8, 174164177/10^8⟩
theorem cell7762_ok : cell7762.linearCheck = true ∨ cell7762.check = true :=
  Or.inl (by decide +kernel)

def cell7763 : QuadraticCell :=
  ⟨24, ![3, 5, 5, 8, 10], ![84, 132, 132, 204, 252], 13089970/10^8, 396663603/10^8⟩
theorem cell7763_ok : cell7763.linearCheck = true ∨ cell7763.check = true :=
  Or.inl (by decide +kernel)

def cell7764 : QuadraticCell :=
  ⟨24, ![3, 5, 5, 8, 11], ![84, 132, 132, 204, 276], 13089970/10^8, 370993200/10^8⟩
theorem cell7764_ok : cell7764.linearCheck = true ∨ cell7764.check = true :=
  Or.inl (by decide +kernel)

def cell7765 : QuadraticCell :=
  ⟨24, ![3, 5, 5, 8, 12], ![84, 132, 132, 204, 300], 13089970/10^8, 344962203/10^8⟩
theorem cell7765_ok : cell7765.linearCheck = true ∨ cell7765.check = true :=
  Or.inl (by decide +kernel)

def cell7766 : QuadraticCell :=
  ⟨24, ![3, 5, 5, 8, 13], ![84, 132, 132, 204, 324], 13089970/10^8, 320469965/10^8⟩
theorem cell7766_ok : cell7766.linearCheck = true ∨ cell7766.check = true :=
  Or.inl (by decide +kernel)

def cell7767 : QuadraticCell :=
  ⟨24, ![3, 5, 5, 8, 20], ![84, 132, 132, 204, 492], 13089970/10^8, 334719722/10^8⟩
theorem cell7767_ok : cell7767.linearCheck = true ∨ cell7767.check = true :=
  Or.inl (by decide +kernel)

def cell7768 : QuadraticCell :=
  ⟨24, ![3, 5, 5, 9, 10], ![84, 132, 132, 228, 252], 13089970/10^8, 377077621/10^8⟩
theorem cell7768_ok : cell7768.linearCheck = true ∨ cell7768.check = true :=
  Or.inl (by decide +kernel)

def cell7769 : QuadraticCell :=
  ⟨24, ![3, 5, 5, 9, 11], ![84, 132, 132, 228, 276], 13089970/10^8, 351655850/10^8⟩
theorem cell7769_ok : cell7769.linearCheck = true ∨ cell7769.check = true :=
  Or.inl (by decide +kernel)

def cell7770 : QuadraticCell :=
  ⟨24, ![3, 5, 5, 9, 12], ![84, 132, 132, 228, 300], 13089970/10^8, 325558853/10^8⟩
theorem cell7770_ok : cell7770.linearCheck = true ∨ cell7770.check = true :=
  Or.inl (by decide +kernel)

def cell7771 : QuadraticCell :=
  ⟨24, ![3, 5, 5, 9, 13], ![84, 132, 132, 228, 324], 13089970/10^8, 300619572/10^8⟩
theorem cell7771_ok : cell7771.linearCheck = true ∨ cell7771.check = true :=
  Or.inr (by decide +kernel)

def cell7772 : QuadraticCell :=
  ⟨24, ![3, 5, 5, 9, 20], ![84, 132, 132, 228, 492], 13089970/10^8, 309137972/10^8⟩
theorem cell7772_ok : cell7772.linearCheck = true ∨ cell7772.check = true :=
  Or.inr (by decide +kernel)

def cell7773 : QuadraticCell :=
  ⟨24, ![3, 5, 5, 10, 10], ![84, 132, 132, 252, 252], 13089970/10^8, 354167860/10^8⟩
theorem cell7773_ok : cell7773.linearCheck = true ∨ cell7773.check = true :=
  Or.inl (by decide +kernel)

def cell7774 : QuadraticCell :=
  ⟨24, ![3, 5, 5, 10, 11], ![84, 132, 132, 252, 276], 13089970/10^8, 328976750/10^8⟩
theorem cell7774_ok : cell7774.linearCheck = true ∨ cell7774.check = true :=
  Or.inl (by decide +kernel)

def cell7775 : QuadraticCell :=
  ⟨24, ![3, 5, 5, 10, 12], ![84, 132, 132, 252, 300], 13089970/10^8, 302874225/10^8⟩
theorem cell7775_ok : cell7775.linearCheck = true ∨ cell7775.check = true :=
  Or.inr (by decide +kernel)

def cell7776 : QuadraticCell :=
  ⟨24, ![3, 5, 5, 11, 11], ![84, 132, 132, 276, 276], 13089970/10^8, 303939958/10^8⟩
theorem cell7776_ok : cell7776.linearCheck = true ∨ cell7776.check = true :=
  Or.inr (by decide +kernel)

def cell7777 : QuadraticCell :=
  ⟨24, ![3, 5, 5, 12, 15], ![84, 132, 132, 300, 372], 13089970/10^8, 187188111/10^8⟩
theorem cell7777_ok : cell7777.linearCheck = true ∨ cell7777.check = true :=
  Or.inr (by decide +kernel)

def cell7778 : QuadraticCell :=
  ⟨24, ![3, 5, 5, 13, 14], ![84, 132, 132, 324, 348], 13089970/10^8, 179130834/10^8⟩
theorem cell7778_ok : cell7778.linearCheck = true ∨ cell7778.check = true :=
  Or.inl (by decide +kernel)

def cell7779 : QuadraticCell :=
  ⟨24, ![3, 5, 5, 13, 15], ![84, 132, 132, 324, 372], 13089970/10^8, 163534269/10^8⟩
theorem cell7779_ok : cell7779.linearCheck = true ∨ cell7779.check = true :=
  Or.inl (by decide +kernel)

def cell7780 : QuadraticCell :=
  ⟨24, ![3, 5, 5, 14, 16], ![84, 132, 132, 348, 396], 13089970/10^8, 142403398/10^8⟩
theorem cell7780_ok : cell7780.linearCheck = true ∨ cell7780.check = true :=
  Or.inl (by decide +kernel)

def cell7781 : QuadraticCell :=
  ⟨24, ![3, 5, 5, 14, 17], ![84, 132, 132, 348, 420], 13089970/10^8, 150925616/10^8⟩
theorem cell7781_ok : cell7781.linearCheck = true ∨ cell7781.check = true :=
  Or.inl (by decide +kernel)

def cell7782 : QuadraticCell :=
  ⟨24, ![3, 5, 5, 15, 16], ![84, 132, 132, 372, 396], 13089970/10^8, 137587594/10^8⟩
theorem cell7782_ok : cell7782.linearCheck = true ∨ cell7782.check = true :=
  Or.inl (by decide +kernel)

def cell7783 : QuadraticCell :=
  ⟨24, ![3, 5, 5, 15, 17], ![84, 132, 132, 372, 420], 13089970/10^8, 150367962/10^8⟩
theorem cell7783_ok : cell7783.linearCheck = true ∨ cell7783.check = true :=
  Or.inl (by decide +kernel)

def cell7784 : QuadraticCell :=
  ⟨24, ![3, 5, 5, 16, 16], ![84, 132, 132, 396, 396], 13089970/10^8, 144287408/10^8⟩
theorem cell7784_ok : cell7784.linearCheck = true ∨ cell7784.check = true :=
  Or.inl (by decide +kernel)

def cell7785 : QuadraticCell :=
  ⟨24, ![3, 5, 5, 16, 17], ![84, 132, 132, 396, 420], 13089970/10^8, 160672210/10^8⟩
theorem cell7785_ok : cell7785.linearCheck = true ∨ cell7785.check = true :=
  Or.inl (by decide +kernel)

def cell7786 : QuadraticCell :=
  ⟨24, ![3, 5, 5, 16, 18], ![84, 132, 132, 396, 444], 13089970/10^8, 183248295/10^8⟩
theorem cell7786_ok : cell7786.linearCheck = true ∨ cell7786.check = true :=
  Or.inr (by decide +kernel)

def cell7787 : QuadraticCell :=
  ⟨24, ![3, 5, 5, 17, 17], ![84, 132, 132, 420, 420], 13089970/10^8, 179374549/10^8⟩
theorem cell7787_ok : cell7787.linearCheck = true ∨ cell7787.check = true :=
  Or.inl (by decide +kernel)

def cell7788 : QuadraticCell :=
  ⟨24, ![3, 5, 6, 6, 12], ![84, 132, 156, 156, 300], 13089970/10^8, 366959267/10^8⟩
theorem cell7788_ok : cell7788.linearCheck = true ∨ cell7788.check = true :=
  Or.inl (by decide +kernel)

def cell7789 : QuadraticCell :=
  ⟨24, ![3, 5, 6, 6, 13], ![84, 132, 156, 156, 324], 13089970/10^8, 343009704/10^8⟩
theorem cell7789_ok : cell7789.linearCheck = true ∨ cell7789.check = true :=
  Or.inl (by decide +kernel)

def cell7790 : QuadraticCell :=
  ⟨24, ![3, 5, 6, 6, 18], ![84, 132, 156, 156, 444], 13089970/10^8, 320868180/10^8⟩
theorem cell7790_ok : cell7790.linearCheck = true ∨ cell7790.check = true :=
  Or.inl (by decide +kernel)

def cell7791 : QuadraticCell :=
  ⟨24, ![3, 5, 6, 6, 19], ![84, 132, 156, 156, 468], 13089970/10^8, 339856801/10^8⟩
theorem cell7791_ok : cell7791.linearCheck = true ∨ cell7791.check = true :=
  Or.inl (by decide +kernel)

def cell7792 : QuadraticCell :=
  ⟨24, ![3, 5, 6, 7, 12], ![84, 132, 156, 180, 300], 13089970/10^8, 357729943/10^8⟩
theorem cell7792_ok : cell7792.linearCheck = true ∨ cell7792.check = true :=
  Or.inl (by decide +kernel)

def cell7793 : QuadraticCell :=
  ⟨24, ![3, 5, 6, 7, 13], ![84, 132, 156, 180, 324], 13089970/10^8, 333117495/10^8⟩
theorem cell7793_ok : cell7793.linearCheck = true ∨ cell7793.check = true :=
  Or.inl (by decide +kernel)

def cell7794 : QuadraticCell :=
  ⟨24, ![3, 5, 6, 7, 18], ![84, 132, 156, 180, 444], 13089970/10^8, 302940753/10^8⟩
theorem cell7794_ok : cell7794.linearCheck = true ∨ cell7794.check = true :=
  Or.inr (by decide +kernel)

def cell7795 : QuadraticCell :=
  ⟨24, ![3, 5, 6, 7, 19], ![84, 132, 156, 180, 468], 13089970/10^8, 320868180/10^8⟩
theorem cell7795_ok : cell7795.linearCheck = true ∨ cell7795.check = true :=
  Or.inl (by decide +kernel)

def cell7796 : QuadraticCell :=
  ⟨24, ![3, 5, 6, 8, 10], ![84, 132, 156, 204, 252], 13089970/10^8, 395301280/10^8⟩
theorem cell7796_ok : cell7796.linearCheck = true ∨ cell7796.check = true :=
  Or.inl (by decide +kernel)

def cell7797 : QuadraticCell :=
  ⟨24, ![3, 5, 6, 8, 11], ![84, 132, 156, 204, 276], 13089970/10^8, 370013249/10^8⟩
theorem cell7797_ok : cell7797.linearCheck = true ∨ cell7797.check = true :=
  Or.inl (by decide +kernel)

def cell7798 : QuadraticCell :=
  ⟨24, ![3, 5, 6, 8, 12], ![84, 132, 156, 204, 300], 13089970/10^8, 343908086/10^8⟩
theorem cell7798_ok : cell7798.linearCheck = true ∨ cell7798.check = true :=
  Or.inl (by decide +kernel)

def cell7799 : QuadraticCell :=
  ⟨24, ![3, 5, 6, 8, 13], ![84, 132, 156, 204, 324], 13089970/10^8, 318782193/10^8⟩
theorem cell7799_ok : cell7799.linearCheck = true ∨ cell7799.check = true :=
  Or.inl (by decide +kernel)

def cell7800 : QuadraticCell :=
  ⟨24, ![3, 5, 6, 8, 14], ![84, 132, 156, 204, 348], 13089970/10^8, 296803750/10^8⟩
theorem cell7800_ok : cell7800.linearCheck = true ∨ cell7800.check = true :=
  Or.inr (by decide +kernel)

def cell7801 : QuadraticCell :=
  ⟨24, ![3, 5, 6, 8, 19], ![84, 132, 156, 204, 468], 13089970/10^8, 298523554/10^8⟩
theorem cell7801_ok : cell7801.linearCheck = true ∨ cell7801.check = true :=
  Or.inr (by decide +kernel)

def cell7802 : QuadraticCell :=
  ⟨24, ![3, 5, 6, 8, 20], ![84, 132, 156, 204, 492], 13089970/10^8, 320868180/10^8⟩
theorem cell7802_ok : cell7802.linearCheck = true ∨ cell7802.check = true :=
  Or.inl (by decide +kernel)

def cell7803 : QuadraticCell :=
  ⟨24, ![3, 5, 6, 9, 10], ![84, 132, 156, 228, 252], 13089970/10^8, 376924904/10^8⟩
theorem cell7803_ok : cell7803.linearCheck = true ∨ cell7803.check = true :=
  Or.inl (by decide +kernel)

def cell7804 : QuadraticCell :=
  ⟨24, ![3, 5, 6, 9, 11], ![84, 132, 156, 228, 276], 13089970/10^8, 351993536/10^8⟩
theorem cell7804_ok : cell7804.linearCheck = true ∨ cell7804.check = true :=
  Or.inl (by decide +kernel)

def cell7805 : QuadraticCell :=
  ⟨24, ![3, 5, 6, 9, 12], ![84, 132, 156, 228, 300], 13089970/10^8, 325923580/10^8⟩
theorem cell7805_ok : cell7805.linearCheck = true ∨ cell7805.check = true :=
  Or.inl (by decide +kernel)

def cell7806 : QuadraticCell :=
  ⟨24, ![3, 5, 6, 9, 13], ![84, 132, 156, 228, 324], 13089970/10^8, 300427992/10^8⟩
theorem cell7806_ok : cell7806.linearCheck = true ∨ cell7806.check = true :=
  Or.inr (by decide +kernel)

def cell7807 : QuadraticCell :=
  ⟨24, ![3, 5, 6, 10, 10], ![84, 132, 156, 252, 252], 13089970/10^8, 354966488/10^8⟩
theorem cell7807_ok : cell7807.linearCheck = true ∨ cell7807.check = true :=
  Or.inl (by decide +kernel)

def cell7808 : QuadraticCell :=
  ⟨24, ![3, 5, 6, 10, 11], ![84, 132, 156, 252, 276], 13089970/10^8, 330370698/10^8⟩
theorem cell7808_ok : cell7808.linearCheck = true ∨ cell7808.check = true :=
  Or.inl (by decide +kernel)

def cell7809 : QuadraticCell :=
  ⟨24, ![3, 5, 6, 10, 12], ![84, 132, 156, 252, 300], 13089970/10^8, 304387734/10^8⟩
theorem cell7809_ok : cell7809.linearCheck = true ∨ cell7809.check = true :=
  Or.inr (by decide +kernel)

def cell7810 : QuadraticCell :=
  ⟨24, ![3, 5, 6, 11, 11], ![84, 132, 156, 276, 276], 13089970/10^8, 306025090/10^8⟩
theorem cell7810_ok : cell7810.linearCheck = true ∨ cell7810.check = true :=
  Or.inr (by decide +kernel)

def cell7811 : QuadraticCell :=
  ⟨24, ![3, 5, 6, 11, 16], ![84, 132, 156, 276, 396], 13089970/10^8, 199672341/10^8⟩
theorem cell7811_ok : cell7811.linearCheck = true ∨ cell7811.check = true :=
  Or.inr (by decide +kernel)

def cell7812 : QuadraticCell :=
  ⟨24, ![3, 5, 6, 11, 17], ![84, 132, 156, 276, 420], 13089970/10^8, 197621669/10^8⟩
theorem cell7812_ok : cell7812.linearCheck = true ∨ cell7812.check = true :=
  Or.inr (by decide +kernel)

def cell7813 : QuadraticCell :=
  ⟨24, ![3, 5, 6, 12, 15], ![84, 132, 156, 300, 372], 13089970/10^8, 185238329/10^8⟩
theorem cell7813_ok : cell7813.linearCheck = true ∨ cell7813.check = true :=
  Or.inr (by decide +kernel)

def cell7814 : QuadraticCell :=
  ⟨24, ![3, 5, 6, 13, 14], ![84, 132, 156, 324, 348], 13089970/10^8, 178809135/10^8⟩
theorem cell7814_ok : cell7814.linearCheck = true ∨ cell7814.check = true :=
  Or.inl (by decide +kernel)

def cell7815 : QuadraticCell :=
  ⟨24, ![3, 5, 6, 13, 15], ![84, 132, 156, 324, 372], 13089970/10^8, 160201577/10^8⟩
theorem cell7815_ok : cell7815.linearCheck = true ∨ cell7815.check = true :=
  Or.inl (by decide +kernel)

def cell7816 : QuadraticCell :=
  ⟨24, ![3, 5, 6, 14, 18], ![84, 132, 156, 348, 444], 13089970/10^8, 150925616/10^8⟩
theorem cell7816_ok : cell7816.linearCheck = true ∨ cell7816.check = true :=
  Or.inl (by decide +kernel)

def cell7817 : QuadraticCell :=
  ⟨24, ![3, 5, 6, 14, 19], ![84, 132, 156, 348, 468], 13089970/10^8, 172683800/10^8⟩
theorem cell7817_ok : cell7817.linearCheck = true ∨ cell7817.check = true :=
  Or.inl (by decide +kernel)

def cell7818 : QuadraticCell :=
  ⟨24, ![3, 5, 6, 14, 20], ![84, 132, 156, 348, 492], 13089970/10^8, 197901172/10^8⟩
theorem cell7818_ok : cell7818.linearCheck = true ∨ cell7818.check = true :=
  Or.inr (by decide +kernel)

def cell7819 : QuadraticCell :=
  ⟨24, ![3, 5, 6, 15, 18], ![84, 132, 156, 372, 444], 13089970/10^8, 150367962/10^8⟩
theorem cell7819_ok : cell7819.linearCheck = true ∨ cell7819.check = true :=
  Or.inl (by decide +kernel)

def cell7820 : QuadraticCell :=
  ⟨24, ![3, 5, 6, 15, 19], ![84, 132, 156, 372, 468], 13089970/10^8, 174164177/10^8⟩
theorem cell7820_ok : cell7820.linearCheck = true ∨ cell7820.check = true :=
  Or.inl (by decide +kernel)

def cell7821 : QuadraticCell :=
  ⟨24, ![3, 5, 6, 16, 16], ![84, 132, 156, 396, 396], 13089970/10^8, 125435121/10^8⟩
theorem cell7821_ok : cell7821.linearCheck = true ∨ cell7821.check = true :=
  Or.inl (by decide +kernel)

def cell7822 : QuadraticCell :=
  ⟨24, ![3, 5, 6, 16, 17], ![84, 132, 156, 396, 420], 13089970/10^8, 139334660/10^8⟩
theorem cell7822_ok : cell7822.linearCheck = true ∨ cell7822.check = true :=
  Or.inl (by decide +kernel)

def cell7823 : QuadraticCell :=
  ⟨24, ![3, 5, 6, 16, 18], ![84, 132, 156, 396, 444], 13089970/10^8, 160672210/10^8⟩
theorem cell7823_ok : cell7823.linearCheck = true ∨ cell7823.check = true :=
  Or.inl (by decide +kernel)

def cell7824 : QuadraticCell :=
  ⟨24, ![3, 5, 6, 16, 19], ![84, 132, 156, 396, 468], 13089970/10^8, 185747029/10^8⟩
theorem cell7824_ok : cell7824.linearCheck = true ∨ cell7824.check = true :=
  Or.inr (by decide +kernel)

def cell7825 : QuadraticCell :=
  ⟨24, ![3, 5, 6, 17, 17], ![84, 132, 156, 420, 420], 13089970/10^8, 156388274/10^8⟩
theorem cell7825_ok : cell7825.linearCheck = true ∨ cell7825.check = true :=
  Or.inl (by decide +kernel)

def cell7826 : QuadraticCell :=
  ⟨24, ![3, 5, 6, 17, 18], ![84, 132, 156, 420, 444], 13089970/10^8, 179374549/10^8⟩
theorem cell7826_ok : cell7826.linearCheck = true ∨ cell7826.check = true :=
  Or.inl (by decide +kernel)

def cell7827 : QuadraticCell :=
  ⟨24, ![3, 5, 7, 7, 12], ![84, 132, 180, 180, 300], 13089970/10^8, 350207492/10^8⟩
theorem cell7827_ok : cell7827.linearCheck = true ∨ cell7827.check = true :=
  Or.inl (by decide +kernel)

def cell7828 : QuadraticCell :=
  ⟨24, ![3, 5, 7, 7, 13], ![84, 132, 180, 180, 324], 13089970/10^8, 325025908/10^8⟩
theorem cell7828_ok : cell7828.linearCheck = true ∨ cell7828.check = true :=
  Or.inl (by decide +kernel)

def cell7829 : QuadraticCell :=
  ⟨24, ![3, 5, 7, 7, 19], ![84, 132, 180, 180, 468], 13089970/10^8, 302940753/10^8⟩
theorem cell7829_ok : cell7829.linearCheck = true ∨ cell7829.check = true :=
  Or.inr (by decide +kernel)

def cell7830 : QuadraticCell :=
  ⟨24, ![3, 5, 7, 8, 10], ![84, 132, 180, 204, 252], 13089970/10^8, 388870103/10^8⟩
theorem cell7830_ok : cell7830.linearCheck = true ∨ cell7830.check = true :=
  Or.inl (by decide +kernel)

def cell7831 : QuadraticCell :=
  ⟨24, ![3, 5, 7, 8, 11], ![84, 132, 180, 204, 276], 13089970/10^8, 364071617/10^8⟩
theorem cell7831_ok : cell7831.linearCheck = true ∨ cell7831.check = true :=
  Or.inl (by decide +kernel)

def cell7832 : QuadraticCell :=
  ⟨24, ![3, 5, 7, 8, 12], ![84, 132, 180, 204, 300], 13089970/10^8, 338029395/10^8⟩
theorem cell7832_ok : cell7832.linearCheck = true ∨ cell7832.check = true :=
  Or.inl (by decide +kernel)

def cell7833 : QuadraticCell :=
  ⟨24, ![3, 5, 7, 8, 13], ![84, 132, 180, 204, 324], 13089970/10^8, 312431091/10^8⟩
theorem cell7833_ok : cell7833.linearCheck = true ∨ cell7833.check = true :=
  Or.inl (by decide +kernel)

def cell7834 : QuadraticCell :=
  ⟨24, ![3, 5, 7, 8, 20], ![84, 132, 180, 204, 492], 13089970/10^8, 302940753/10^8⟩
theorem cell7834_ok : cell7834.linearCheck = true ∨ cell7834.check = true :=
  Or.inr (by decide +kernel)

def cell7835 : QuadraticCell :=
  ⟨24, ![3, 5, 7, 9, 10], ![84, 132, 180, 228, 252], 13089970/10^8, 371765521/10^8⟩
theorem cell7835_ok : cell7835.linearCheck = true ∨ cell7835.check = true :=
  Or.inl (by decide +kernel)

def cell7836 : QuadraticCell :=
  ⟨24, ![3, 5, 7, 9, 11], ![84, 132, 180, 228, 276], 13089970/10^8, 347445178/10^8⟩
theorem cell7836_ok : cell7836.linearCheck = true ∨ cell7836.check = true :=
  Or.inl (by decide +kernel)

def cell7837 : QuadraticCell :=
  ⟨24, ![3, 5, 7, 9, 12], ![84, 132, 180, 228, 300], 13089970/10^8, 321555041/10^8⟩
theorem cell7837_ok : cell7837.linearCheck = true ∨ cell7837.check = true :=
  Or.inl (by decide +kernel)

def cell7838 : QuadraticCell :=
  ⟨24, ![3, 5, 7, 10, 10], ![84, 132, 180, 252, 252], 13089970/10^8, 350859216/10^8⟩
theorem cell7838_ok : cell7838.linearCheck = true ∨ cell7838.check = true :=
  Or.inl (by decide +kernel)

def cell7839 : QuadraticCell :=
  ⟨24, ![3, 5, 7, 10, 11], ![84, 132, 180, 252, 276], 13089970/10^8, 326997345/10^8⟩
theorem cell7839_ok : cell7839.linearCheck = true ∨ cell7839.check = true :=
  Or.inl (by decide +kernel)

def cell7840 : QuadraticCell :=
  ⟨24, ![3, 5, 7, 11, 11], ![84, 132, 180, 276, 276], 13089970/10^8, 303505033/10^8⟩
theorem cell7840_ok : cell7840.linearCheck = true ∨ cell7840.check = true :=
  Or.inr (by decide +kernel)

def cell7841 : QuadraticCell :=
  ⟨24, ![3, 5, 7, 11, 16], ![84, 132, 180, 276, 396], 13089970/10^8, 191540456/10^8⟩
theorem cell7841_ok : cell7841.linearCheck = true ∨ cell7841.check = true :=
  Or.inr (by decide +kernel)

def cell7842 : QuadraticCell :=
  ⟨24, ![3, 5, 7, 11, 17], ![84, 132, 180, 276, 420], 13089970/10^8, 186259665/10^8⟩
theorem cell7842_ok : cell7842.linearCheck = true ∨ cell7842.check = true :=
  Or.inr (by decide +kernel)

def cell7843 : QuadraticCell :=
  ⟨24, ![3, 5, 7, 11, 18], ![84, 132, 180, 276, 444], 13089970/10^8, 191309114/10^8⟩
theorem cell7843_ok : cell7843.linearCheck = true ∨ cell7843.check = true :=
  Or.inr (by decide +kernel)

def cell7844 : QuadraticCell :=
  ⟨24, ![3, 5, 7, 12, 15], ![84, 132, 180, 300, 372], 13089970/10^8, 180134578/10^8⟩
theorem cell7844_ok : cell7844.linearCheck = true ∨ cell7844.check = true :=
  Or.inr (by decide +kernel)

def cell7845 : QuadraticCell :=
  ⟨24, ![3, 5, 7, 13, 14], ![84, 132, 180, 324, 348], 13089970/10^8, 175469137/10^8⟩
theorem cell7845_ok : cell7845.linearCheck = true ∨ cell7845.check = true :=
  Or.inl (by decide +kernel)

def cell7846 : QuadraticCell :=
  ⟨24, ![3, 5, 7, 13, 15], ![84, 132, 180, 324, 372], 13089970/10^8, 154271750/10^8⟩
theorem cell7846_ok : cell7846.linearCheck = true ∨ cell7846.check = true :=
  Or.inl (by decide +kernel)

def cell7847 : QuadraticCell :=
  ⟨24, ![3, 5, 7, 13, 20], ![84, 132, 180, 324, 492], 13089970/10^8, 185301959/10^8⟩
theorem cell7847_ok : cell7847.linearCheck = true ∨ cell7847.check = true :=
  Or.inr (by decide +kernel)

def cell7848 : QuadraticCell :=
  ⟨24, ![3, 5, 7, 14, 18], ![84, 132, 180, 348, 444], 13089970/10^8, 130768327/10^8⟩
theorem cell7848_ok : cell7848.linearCheck = true ∨ cell7848.check = true :=
  Or.inl (by decide +kernel)

def cell7849 : QuadraticCell :=
  ⟨24, ![3, 5, 7, 14, 19], ![84, 132, 180, 348, 468], 13089970/10^8, 150925616/10^8⟩
theorem cell7849_ok : cell7849.linearCheck = true ∨ cell7849.check = true :=
  Or.inl (by decide +kernel)

def cell7850 : QuadraticCell :=
  ⟨24, ![3, 5, 7, 14, 20], ![84, 132, 180, 348, 492], 13089970/10^8, 175519787/10^8⟩
theorem cell7850_ok : cell7850.linearCheck = true ∨ cell7850.check = true :=
  Or.inl (by decide +kernel)

def cell7851 : QuadraticCell :=
  ⟨24, ![3, 5, 7, 15, 18], ![84, 132, 180, 372, 444], 13089970/10^8, 127478838/10^8⟩
theorem cell7851_ok : cell7851.linearCheck = true ∨ cell7851.check = true :=
  Or.inl (by decide +kernel)

def cell7852 : QuadraticCell :=
  ⟨24, ![3, 5, 7, 15, 19], ![84, 132, 180, 372, 468], 13089970/10^8, 150367962/10^8⟩
theorem cell7852_ok : cell7852.linearCheck = true ∨ cell7852.check = true :=
  Or.inl (by decide +kernel)

def cell7853 : QuadraticCell :=
  ⟨24, ![3, 5, 7, 15, 20], ![84, 132, 180, 372, 492], 13089970/10^8, 176045278/10^8⟩
theorem cell7853_ok : cell7853.linearCheck = true ∨ cell7853.check = true :=
  Or.inl (by decide +kernel)

def cell7854 : QuadraticCell :=
  ⟨24, ![3, 5, 7, 16, 16], ![84, 132, 180, 396, 396], 13089970/10^8, 104438621/10^8⟩
theorem cell7854_ok : cell7854.linearCheck = true ∨ cell7854.check = true :=
  Or.inl (by decide +kernel)

def cell7855 : QuadraticCell :=
  ⟨24, ![3, 5, 7, 16, 17], ![84, 132, 180, 396, 420], 13089970/10^8, 115789634/10^8⟩
theorem cell7855_ok : cell7855.linearCheck = true ∨ cell7855.check = true :=
  Or.inl (by decide +kernel)

def cell7856 : QuadraticCell :=
  ⟨24, ![3, 5, 7, 16, 18], ![84, 132, 180, 396, 444], 13089970/10^8, 135985757/10^8⟩
theorem cell7856_ok : cell7856.linearCheck = true ∨ cell7856.check = true :=
  Or.inl (by decide +kernel)

def cell7857 : QuadraticCell :=
  ⟨24, ![3, 5, 7, 16, 19], ![84, 132, 180, 396, 468], 13089970/10^8, 160672210/10^8⟩
theorem cell7857_ok : cell7857.linearCheck = true ∨ cell7857.check = true :=
  Or.inl (by decide +kernel)

def cell7858 : QuadraticCell :=
  ⟨24, ![3, 5, 7, 16, 20], ![84, 132, 180, 396, 492], 13089970/10^8, 186757753/10^8⟩
theorem cell7858_ok : cell7858.linearCheck = true ∨ cell7858.check = true :=
  Or.inr (by decide +kernel)

def cell7859 : QuadraticCell :=
  ⟨24, ![3, 5, 7, 17, 17], ![84, 132, 180, 420, 420], 13089970/10^8, 131415449/10^8⟩
theorem cell7859_ok : cell7859.linearCheck = true ∨ cell7859.check = true :=
  Or.inl (by decide +kernel)

def cell7860 : QuadraticCell :=
  ⟨24, ![3, 5, 7, 17, 18], ![84, 132, 180, 420, 444], 13089970/10^8, 153855230/10^8⟩
theorem cell7860_ok : cell7860.linearCheck = true ∨ cell7860.check = true :=
  Or.inl (by decide +kernel)

def cell7861 : QuadraticCell :=
  ⟨24, ![3, 5, 7, 17, 19], ![84, 132, 180, 420, 468], 13089970/10^8, 179374549/10^8⟩
theorem cell7861_ok : cell7861.linearCheck = true ∨ cell7861.check = true :=
  Or.inl (by decide +kernel)

def cell7862 : QuadraticCell :=
  ⟨24, ![3, 5, 7, 18, 18], ![84, 132, 180, 444, 444], 13089970/10^8, 177301467/10^8⟩
theorem cell7862_ok : cell7862.linearCheck = true ∨ cell7862.check = true :=
  Or.inl (by decide +kernel)

def cell7863 : QuadraticCell :=
  ⟨24, ![3, 5, 8, 8, 12], ![84, 132, 204, 204, 300], 13089970/10^8, 327483470/10^8⟩
theorem cell7863_ok : cell7863.linearCheck = true ∨ cell7863.check = true :=
  Or.inl (by decide +kernel)

def cell7864 : QuadraticCell :=
  ⟨24, ![3, 5, 8, 8, 13], ![84, 132, 204, 204, 324], 13089970/10^8, 301575032/10^8⟩
theorem cell7864_ok : cell7864.linearCheck = true ∨ cell7864.check = true :=
  Or.inr (by decide +kernel)

def cell7865 : QuadraticCell :=
  ⟨24, ![3, 5, 8, 9, 12], ![84, 132, 204, 228, 300], 13089970/10^8, 312563146/10^8⟩
theorem cell7865_ok : cell7865.linearCheck = true ∨ cell7865.check = true :=
  Or.inl (by decide +kernel)

def cell7866 : QuadraticCell :=
  ⟨24, ![3, 5, 8, 10, 17], ![84, 132, 204, 252, 420], 13089970/10^8, 197086066/10^8⟩
theorem cell7866_ok : cell7866.linearCheck = true ∨ cell7866.check = true :=
  Or.inr (by decide +kernel)

def cell7867 : QuadraticCell :=
  ⟨24, ![3, 5, 8, 10, 18], ![84, 132, 204, 252, 444], 13089970/10^8, 199804478/10^8⟩
theorem cell7867_ok : cell7867.linearCheck = true ∨ cell7867.check = true :=
  Or.inr (by decide +kernel)

def cell7868 : QuadraticCell :=
  ⟨24, ![3, 5, 8, 11, 16], ![84, 132, 204, 276, 396], 13089970/10^8, 180134578/10^8⟩
theorem cell7868_ok : cell7868.linearCheck = true ∨ cell7868.check = true :=
  Or.inr (by decide +kernel)

def cell7869 : QuadraticCell :=
  ⟨24, ![3, 5, 8, 11, 17], ![84, 132, 204, 276, 420], 13089970/10^8, 171725419/10^8⟩
theorem cell7869_ok : cell7869.linearCheck = true ∨ cell7869.check = true :=
  Or.inl (by decide +kernel)

def cell7870 : QuadraticCell :=
  ⟨24, ![3, 5, 8, 11, 18], ![84, 132, 204, 276, 444], 13089970/10^8, 173826838/10^8⟩
theorem cell7870_ok : cell7870.linearCheck = true ∨ cell7870.check = true :=
  Or.inl (by decide +kernel)

def cell7871 : QuadraticCell :=
  ⟨24, ![3, 5, 8, 11, 19], ![84, 132, 204, 276, 468], 13089970/10^8, 185950077/10^8⟩
theorem cell7871_ok : cell7871.linearCheck = true ∨ cell7871.check = true :=
  Or.inr (by decide +kernel)

def cell7872 : QuadraticCell :=
  ⟨24, ![3, 5, 8, 12, 15], ![84, 132, 204, 300, 372], 13089970/10^8, 171965557/10^8⟩
theorem cell7872_ok : cell7872.linearCheck = true ∨ cell7872.check = true :=
  Or.inl (by decide +kernel)

def cell7873 : QuadraticCell :=
  ⟨24, ![3, 5, 8, 12, 20], ![84, 132, 204, 300, 492], 13089970/10^8, 181545716/10^8⟩
theorem cell7873_ok : cell7873.linearCheck = true ∨ cell7873.check = true :=
  Or.inr (by decide +kernel)

def cell7874 : QuadraticCell :=
  ⟨24, ![3, 5, 8, 13, 14], ![84, 132, 204, 324, 348], 13089970/10^8, 169170412/10^8⟩
theorem cell7874_ok : cell7874.linearCheck = true ∨ cell7874.check = true :=
  Or.inl (by decide +kernel)

def cell7875 : QuadraticCell :=
  ⟨24, ![3, 5, 8, 13, 15], ![84, 132, 204, 324, 372], 13089970/10^8, 145863708/10^8⟩
theorem cell7875_ok : cell7875.linearCheck = true ∨ cell7875.check = true :=
  Or.inl (by decide +kernel)

def cell7876 : QuadraticCell :=
  ⟨24, ![3, 5, 8, 13, 20], ![84, 132, 204, 324, 492], 13089970/10^8, 162197910/10^8⟩
theorem cell7876_ok : cell7876.linearCheck = true ∨ cell7876.check = true :=
  Or.inl (by decide +kernel)

def cell7877 : QuadraticCell :=
  ⟨24, ![3, 5, 8, 14, 20], ![84, 132, 204, 348, 492], 13089970/10^8, 150925616/10^8⟩
theorem cell7877_ok : cell7877.linearCheck = true ∨ cell7877.check = true :=
  Or.inl (by decide +kernel)

def cell7878 : QuadraticCell :=
  ⟨24, ![3, 5, 8, 15, 20], ![84, 132, 204, 372, 492], 13089970/10^8, 150367962/10^8⟩
theorem cell7878_ok : cell7878.linearCheck = true ∨ cell7878.check = true :=
  Or.inl (by decide +kernel)

def cell7879 : QuadraticCell :=
  ⟨24, ![3, 5, 8, 16, 18], ![84, 132, 204, 396, 444], 13089970/10^8, 110039623/10^8⟩
theorem cell7879_ok : cell7879.linearCheck = true ∨ cell7879.check = true :=
  Or.inl (by decide +kernel)

def cell7880 : QuadraticCell :=
  ⟨24, ![3, 5, 8, 16, 19], ![84, 132, 204, 396, 468], 13089970/10^8, 134594304/10^8⟩
theorem cell7880_ok : cell7880.linearCheck = true ∨ cell7880.check = true :=
  Or.inl (by decide +kernel)

def cell7881 : QuadraticCell :=
  ⟨24, ![3, 5, 8, 16, 20], ![84, 132, 204, 396, 492], 13089970/10^8, 160672210/10^8⟩
theorem cell7881_ok : cell7881.linearCheck = true ∨ cell7881.check = true :=
  Or.inl (by decide +kernel)

def cell7882 : QuadraticCell :=
  ⟨24, ![3, 5, 8, 17, 18], ![84, 132, 204, 420, 444], 13089970/10^8, 127766432/10^8⟩
theorem cell7882_ok : cell7882.linearCheck = true ∨ cell7882.check = true :=
  Or.inl (by decide +kernel)

def cell7883 : QuadraticCell :=
  ⟨24, ![3, 5, 8, 17, 19], ![84, 132, 204, 420, 468], 13089970/10^8, 153334709/10^8⟩
theorem cell7883_ok : cell7883.linearCheck = true ∨ cell7883.check = true :=
  Or.inl (by decide +kernel)

def cell7884 : QuadraticCell :=
  ⟨24, ![3, 5, 8, 17, 20], ![84, 132, 204, 420, 492], 13089970/10^8, 179374549/10^8⟩
theorem cell7884_ok : cell7884.linearCheck = true ∨ cell7884.check = true :=
  Or.inl (by decide +kernel)

def cell7885 : QuadraticCell :=
  ⟨24, ![3, 5, 8, 18, 18], ![84, 132, 204, 444, 444], 13089970/10^8, 151354801/10^8⟩
theorem cell7885_ok : cell7885.linearCheck = true ∨ cell7885.check = true :=
  Or.inl (by decide +kernel)

def cell7886 : QuadraticCell :=
  ⟨24, ![3, 5, 8, 18, 19], ![84, 132, 204, 444, 468], 13089970/10^8, 177234513/10^8⟩
theorem cell7886_ok : cell7886.linearCheck = true ∨ cell7886.check = true :=
  Or.inl (by decide +kernel)

def cell7887 : QuadraticCell :=
  ⟨24, ![3, 5, 9, 9, 17], ![84, 132, 228, 228, 420], 13089970/10^8, 201099715/10^8⟩
theorem cell7887_ok : cell7887.linearCheck = true ∨ cell7887.check = true :=
  Or.inr (by decide +kernel)

def cell7888 : QuadraticCell :=
  ⟨24, ![3, 5, 9, 10, 16], ![84, 132, 228, 252, 396], 13089970/10^8, 188714168/10^8⟩
theorem cell7888_ok : cell7888.linearCheck = true ∨ cell7888.check = true :=
  Or.inr (by decide +kernel)

def cell7889 : QuadraticCell :=
  ⟨24, ![3, 5, 9, 10, 17], ![84, 132, 228, 252, 420], 13089970/10^8, 178809135/10^8⟩
theorem cell7889_ok : cell7889.linearCheck = true ∨ cell7889.check = true :=
  Or.inl (by decide +kernel)

def cell7890 : QuadraticCell :=
  ⟨24, ![3, 5, 9, 10, 18], ![84, 132, 228, 252, 444], 13089970/10^8, 179130834/10^8⟩
theorem cell7890_ok : cell7890.linearCheck = true ∨ cell7890.check = true :=
  Or.inl (by decide +kernel)

def cell7891 : QuadraticCell :=
  ⟨24, ![3, 5, 9, 10, 19], ![84, 132, 228, 252, 468], 13089970/10^8, 189606531/10^8⟩
theorem cell7891_ok : cell7891.linearCheck = true ∨ cell7891.check = true :=
  Or.inr (by decide +kernel)

def cell7892 : QuadraticCell :=
  ⟨24, ![3, 5, 9, 11, 15], ![84, 132, 228, 276, 372], 13089970/10^8, 185027209/10^8⟩
theorem cell7892_ok : cell7892.linearCheck = true ∨ cell7892.check = true :=
  Or.inr (by decide +kernel)

def cell7893 : QuadraticCell :=
  ⟨24, ![3, 5, 9, 11, 16], ![84, 132, 228, 276, 396], 13089970/10^8, 165650545/10^8⟩
theorem cell7893_ok : cell7893.linearCheck = true ∨ cell7893.check = true :=
  Or.inl (by decide +kernel)

def cell7894 : QuadraticCell :=
  ⟨24, ![3, 5, 9, 11, 17], ![84, 132, 228, 276, 420], 13089970/10^8, 154271750/10^8⟩
theorem cell7894_ok : cell7894.linearCheck = true ∨ cell7894.check = true :=
  Or.inl (by decide +kernel)

def cell7895 : QuadraticCell :=
  ⟨24, ![3, 5, 9, 11, 18], ![84, 132, 228, 276, 444], 13089970/10^8, 153499706/10^8⟩
theorem cell7895_ok : cell7895.linearCheck = true ∨ cell7895.check = true :=
  Or.inl (by decide +kernel)

def cell7896 : QuadraticCell :=
  ⟨24, ![3, 5, 9, 11, 19], ![84, 132, 228, 276, 468], 13089970/10^8, 163534269/10^8⟩
theorem cell7896_ok : cell7896.linearCheck = true ∨ cell7896.check = true :=
  Or.inl (by decide +kernel)

def cell7897 : QuadraticCell :=
  ⟨24, ![3, 5, 9, 11, 20], ![84, 132, 228, 276, 492], 13089970/10^8, 182007869/10^8⟩
theorem cell7897_ok : cell7897.linearCheck = true ∨ cell7897.check = true :=
  Or.inr (by decide +kernel)

def cell7898 : QuadraticCell :=
  ⟨24, ![3, 5, 9, 12, 14], ![84, 132, 228, 300, 348], 13089970/10^8, 185480688/10^8⟩
theorem cell7898_ok : cell7898.linearCheck = true ∨ cell7898.check = true :=
  Or.inr (by decide +kernel)

def cell7899 : QuadraticCell :=
  ⟨24, ![3, 5, 9, 12, 15], ![84, 132, 228, 300, 372], 13089970/10^8, 160873599/10^8⟩
theorem cell7899_ok : cell7899.linearCheck = true ∨ cell7899.check = true :=
  Or.inl (by decide +kernel)

def cell7900 : QuadraticCell :=
  ⟨24, ![3, 5, 9, 12, 20], ![84, 132, 228, 300, 492], 13089970/10^8, 157391586/10^8⟩
theorem cell7900_ok : cell7900.linearCheck = true ∨ cell7900.check = true :=
  Or.inl (by decide +kernel)

def cell7901 : QuadraticCell :=
  ⟨24, ![3, 5, 9, 13, 13], ![84, 132, 228, 324, 324], 13089970/10^8, 186126292/10^8⟩
theorem cell7901_ok : cell7901.linearCheck = true ∨ cell7901.check = true :=
  Or.inr (by decide +kernel)

def cell7902 : QuadraticCell :=
  ⟨24, ![3, 5, 9, 13, 14], ![84, 132, 228, 324, 348], 13089970/10^8, 160025853/10^8⟩
theorem cell7902_ok : cell7902.linearCheck = true ∨ cell7902.check = true :=
  Or.inl (by decide +kernel)

def cell7903 : QuadraticCell :=
  ⟨24, ![3, 5, 9, 13, 15], ![84, 132, 228, 324, 372], 13089970/10^8, 135151273/10^8⟩
theorem cell7903_ok : cell7903.linearCheck = true ∨ cell7903.check = true :=
  Or.inl (by decide +kernel)

def cell7904 : QuadraticCell :=
  ⟨24, ![3, 5, 9, 13, 20], ![84, 132, 228, 324, 492], 13089970/10^8, 137123703/10^8⟩
theorem cell7904_ok : cell7904.linearCheck = true ∨ cell7904.check = true :=
  Or.inl (by decide +kernel)

def cell7905 : QuadraticCell :=
  ⟨24, ![3, 5, 9, 14, 20], ![84, 132, 228, 348, 492], 13089970/10^8, 125004205/10^8⟩
theorem cell7905_ok : cell7905.linearCheck = true ∨ cell7905.check = true :=
  Or.inl (by decide +kernel)

def cell7906 : QuadraticCell :=
  ⟨24, ![3, 5, 9, 15, 20], ![84, 132, 228, 372, 492], 13089970/10^8, 124330341/10^8⟩
theorem cell7906_ok : cell7906.linearCheck = true ∨ cell7906.check = true :=
  Or.inl (by decide +kernel)

def cell7907 : QuadraticCell :=
  ⟨24, ![3, 5, 9, 16, 18], ![84, 132, 228, 396, 444], 13089970/10^8, 84263606/10^8⟩
theorem cell7907_ok : cell7907.linearCheck = true ∨ cell7907.check = true :=
  Or.inl (by decide +kernel)

def cell7908 : QuadraticCell :=
  ⟨24, ![3, 5, 9, 16, 19], ![84, 132, 228, 396, 468], 13089970/10^8, 109210345/10^8⟩
theorem cell7908_ok : cell7908.linearCheck = true ∨ cell7908.check = true :=
  Or.inl (by decide +kernel)

def cell7909 : QuadraticCell :=
  ⟨24, ![3, 5, 9, 16, 20], ![84, 132, 228, 396, 492], 13089970/10^8, 135315582/10^8⟩
theorem cell7909_ok : cell7909.linearCheck = true ∨ cell7909.check = true :=
  Or.inl (by decide +kernel)

def cell7910 : QuadraticCell :=
  ⟨24, ![3, 5, 9, 17, 18], ![84, 132, 228, 420, 444], 13089970/10^8, 103123297/10^8⟩
theorem cell7910_ok : cell7910.linearCheck = true ∨ cell7910.check = true :=
  Or.inl (by decide +kernel)

def cell7911 : QuadraticCell :=
  ⟨24, ![3, 5, 9, 17, 19], ![84, 132, 228, 420, 468], 13089970/10^8, 129001250/10^8⟩
theorem cell7911_ok : cell7911.linearCheck = true ∨ cell7911.check = true :=
  Or.inl (by decide +kernel)

def cell7912 : QuadraticCell :=
  ⟨24, ![3, 5, 9, 17, 20], ![84, 132, 228, 420, 492], 13089970/10^8, 154882191/10^8⟩
theorem cell7912_ok : cell7912.linearCheck = true ∨ cell7912.check = true :=
  Or.inl (by decide +kernel)

def cell7913 : QuadraticCell :=
  ⟨24, ![3, 5, 9, 18, 18], ![84, 132, 228, 444, 444], 13089970/10^8, 127493788/10^8⟩
theorem cell7913_ok : cell7913.linearCheck = true ∨ cell7913.check = true :=
  Or.inl (by decide +kernel)

def cell7914 : QuadraticCell :=
  ⟨24, ![3, 5, 9, 18, 19], ![84, 132, 228, 444, 468], 13089970/10^8, 153551616/10^8⟩
theorem cell7914_ok : cell7914.linearCheck = true ∨ cell7914.check = true :=
  Or.inl (by decide +kernel)

def cell7915 : QuadraticCell :=
  ⟨24, ![3, 5, 9, 18, 20], ![84, 132, 228, 444, 492], 13089970/10^8, 179180450/10^8⟩
theorem cell7915_ok : cell7915.linearCheck = true ∨ cell7915.check = true :=
  Or.inl (by decide +kernel)

def cell7916 : QuadraticCell :=
  ⟨24, ![3, 5, 9, 19, 19], ![84, 132, 228, 468, 468], 13089970/10^8, 179623213/10^8⟩
theorem cell7916_ok : cell7916.linearCheck = true ∨ cell7916.check = true :=
  Or.inr (by decide +kernel)

def cell7917 : QuadraticCell :=
  ⟨24, ![3, 5, 10, 10, 20], ![84, 132, 252, 252, 492], 13089970/10^8, 182665747/10^8⟩
theorem cell7917_ok : cell7917.linearCheck = true ∨ cell7917.check = true :=
  Or.inr (by decide +kernel)

def cell7918 : QuadraticCell :=
  ⟨24, ![3, 5, 10, 11, 15], ![84, 132, 252, 276, 372], 13089970/10^8, 169702485/10^8⟩
theorem cell7918_ok : cell7918.linearCheck = true ∨ cell7918.check = true :=
  Or.inl (by decide +kernel)

def cell7919 : QuadraticCell :=
  ⟨24, ![3, 5, 10, 11, 20], ![84, 132, 252, 276, 492], 13089970/10^8, 156564228/10^8⟩
theorem cell7919_ok : cell7919.linearCheck = true ∨ cell7919.check = true :=
  Or.inl (by decide +kernel)

def cell7920 : QuadraticCell :=
  ⟨24, ![3, 5, 10, 16, 20], ![84, 132, 252, 396, 492], 13089970/10^8, 113464410/10^8⟩
theorem cell7920_ok : cell7920.linearCheck = true ∨ cell7920.check = true :=
  Or.inl (by decide +kernel)

def cell7921 : QuadraticCell :=
  ⟨24, ![3, 5, 10, 17, 20], ![84, 132, 252, 420, 492], 13089970/10^8, 134905882/10^8⟩
theorem cell7921_ok : cell7921.linearCheck = true ∨ cell7921.check = true :=
  Or.inl (by decide +kernel)

def cell7922 : QuadraticCell :=
  ⟨24, ![3, 5, 10, 18, 18], ![84, 132, 252, 444, 444], 13089970/10^8, 109217276/10^8⟩
theorem cell7922_ok : cell7922.linearCheck = true ∨ cell7922.check = true :=
  Or.inl (by decide +kernel)

def cell7923 : QuadraticCell :=
  ⟨24, ![3, 5, 10, 18, 19], ![84, 132, 252, 444, 468], 13089970/10^8, 135233439/10^8⟩
theorem cell7923_ok : cell7923.linearCheck = true ∨ cell7923.check = true :=
  Or.inl (by decide +kernel)

def cell7924 : QuadraticCell :=
  ⟨24, ![3, 5, 10, 18, 20], ![84, 132, 252, 444, 492], 13089970/10^8, 160110130/10^8⟩
theorem cell7924_ok : cell7924.linearCheck = true ∨ cell7924.check = true :=
  Or.inl (by decide +kernel)

def cell7925 : QuadraticCell :=
  ⟨24, ![3, 5, 10, 19, 19], ![84, 132, 252, 468, 468], 13089970/10^8, 161278392/10^8⟩
theorem cell7925_ok : cell7925.linearCheck = true ∨ cell7925.check = true :=
  Or.inl (by decide +kernel)

def cell7926 : QuadraticCell :=
  ⟨24, ![3, 5, 11, 11, 14], ![84, 132, 276, 276, 348], 13089970/10^8, 177214611/10^8⟩
theorem cell7926_ok : cell7926.linearCheck = true ∨ cell7926.check = true :=
  Or.inl (by decide +kernel)

def cell7927 : QuadraticCell :=
  ⟨24, ![3, 5, 11, 11, 15], ![84, 132, 276, 276, 372], 13089970/10^8, 151501582/10^8⟩
theorem cell7927_ok : cell7927.linearCheck = true ∨ cell7927.check = true :=
  Or.inl (by decide +kernel)

def cell7928 : QuadraticCell :=
  ⟨24, ![3, 5, 11, 11, 20], ![84, 132, 276, 276, 492], 13089970/10^8, 130464198/10^8⟩
theorem cell7928_ok : cell7928.linearCheck = true ∨ cell7928.check = true :=
  Or.inl (by decide +kernel)

def cell7929 : QuadraticCell :=
  ⟨24, ![3, 5, 11, 16, 20], ![84, 132, 276, 396, 492], 13089970/10^8, 99386212/10^8⟩
theorem cell7929_ok : cell7929.linearCheck = true ∨ cell7929.check = true :=
  Or.inl (by decide +kernel)

def cell7930 : QuadraticCell :=
  ⟨24, ![3, 5, 11, 17, 20], ![84, 132, 276, 420, 492], 13089970/10^8, 123300623/10^8⟩
theorem cell7930_ok : cell7930.linearCheck = true ∨ cell7930.check = true :=
  Or.inl (by decide +kernel)

def cell7931 : QuadraticCell :=
  ⟨24, ![3, 5, 11, 18, 18], ![84, 132, 276, 444, 444], 13089970/10^8, 101115503/10^8⟩
theorem cell7931_ok : cell7931.linearCheck = true ∨ cell7931.check = true :=
  Or.inl (by decide +kernel)

def cell7932 : QuadraticCell :=
  ⟨24, ![3, 5, 11, 18, 19], ![84, 132, 276, 444, 468], 13089970/10^8, 126105239/10^8⟩
theorem cell7932_ok : cell7932.linearCheck = true ∨ cell7932.check = true :=
  Or.inl (by decide +kernel)

def cell7933 : QuadraticCell :=
  ⟨24, ![3, 5, 11, 18, 20], ![84, 132, 276, 444, 492], 13089970/10^8, 149284757/10^8⟩
theorem cell7933_ok : cell7933.linearCheck = true ∨ cell7933.check = true :=
  Or.inl (by decide +kernel)

def cell7934 : QuadraticCell :=
  ⟨24, ![3, 5, 11, 19, 19], ![84, 132, 276, 468, 468], 13089970/10^8, 151471728/10^8⟩
theorem cell7934_ok : cell7934.linearCheck = true ∨ cell7934.check = true :=
  Or.inl (by decide +kernel)

def cell7935 : QuadraticCell :=
  ⟨24, ![3, 5, 12, 16, 20], ![84, 132, 300, 396, 492], 13089970/10^8, 97595375/10^8⟩
theorem cell7935_ok : cell7935.linearCheck = true ∨ cell7935.check = true :=
  Or.inl (by decide +kernel)

def cell7936 : QuadraticCell :=
  ⟨24, ![3, 5, 12, 17, 20], ![84, 132, 300, 420, 492], 13089970/10^8, 123300623/10^8⟩
theorem cell7936_ok : cell7936.linearCheck = true ∨ cell7936.check = true :=
  Or.inl (by decide +kernel)

def cell7937 : QuadraticCell :=
  ⟨24, ![3, 5, 12, 18, 18], ![84, 132, 300, 444, 444], 13089970/10^8, 106106504/10^8⟩
theorem cell7937_ok : cell7937.linearCheck = true ∨ cell7937.check = true :=
  Or.inl (by decide +kernel)

def cell7938 : QuadraticCell :=
  ⟨24, ![3, 5, 12, 18, 19], ![84, 132, 300, 444, 468], 13089970/10^8, 128778937/10^8⟩
theorem cell7938_ok : cell7938.linearCheck = true ∨ cell7938.check = true :=
  Or.inl (by decide +kernel)

def cell7939 : QuadraticCell :=
  ⟨24, ![3, 5, 12, 19, 19], ![84, 132, 300, 468, 468], 13089970/10^8, 152552962/10^8⟩
theorem cell7939_ok : cell7939.linearCheck = true ∨ cell7939.check = true :=
  Or.inl (by decide +kernel)

def cell7940 : QuadraticCell :=
  ⟨24, ![3, 5, 13, 16, 20], ![84, 132, 324, 396, 492], 13089970/10^8, 108811429/10^8⟩
theorem cell7940_ok : cell7940.linearCheck = true ∨ cell7940.check = true :=
  Or.inl (by decide +kernel)

def cell7941 : QuadraticCell :=
  ⟨24, ![3, 5, 13, 17, 20], ![84, 132, 324, 420, 492], 13089970/10^8, 134905882/10^8⟩
theorem cell7941_ok : cell7941.linearCheck = true ∨ cell7941.check = true :=
  Or.inl (by decide +kernel)

def cell7942 : QuadraticCell :=
  ⟨24, ![3, 5, 13, 18, 18], ![84, 132, 324, 444, 444], 13089970/10^8, 122313805/10^8⟩
theorem cell7942_ok : cell7942.linearCheck = true ∨ cell7942.check = true :=
  Or.inl (by decide +kernel)

def cell7943 : QuadraticCell :=
  ⟨24, ![3, 5, 13, 18, 19], ![84, 132, 324, 444, 468], 13089970/10^8, 142429251/10^8⟩
theorem cell7943_ok : cell7943.linearCheck = true ∨ cell7943.check = true :=
  Or.inl (by decide +kernel)

def cell7944 : QuadraticCell :=
  ⟨24, ![3, 5, 13, 19, 19], ![84, 132, 324, 468, 468], 13089970/10^8, 164239103/10^8⟩
theorem cell7944_ok : cell7944.linearCheck = true ∨ cell7944.check = true :=
  Or.inl (by decide +kernel)

def cell7945 : QuadraticCell :=
  ⟨24, ![3, 5, 14, 14, 20], ![84, 132, 348, 348, 492], 13089970/10^8, 79419990/10^8⟩
theorem cell7945_ok : cell7945.linearCheck = true ∨ cell7945.check = true :=
  Or.inl (by decide +kernel)

def cell7946 : QuadraticCell :=
  ⟨24, ![3, 5, 14, 15, 20], ![84, 132, 348, 372, 492], 13089970/10^8, 103123297/10^8⟩
theorem cell7946_ok : cell7946.linearCheck = true ∨ cell7946.check = true :=
  Or.inl (by decide +kernel)

def cell7947 : QuadraticCell :=
  ⟨24, ![3, 5, 14, 16, 18], ![84, 132, 348, 396, 444], 13089970/10^8, 101384061/10^8⟩
theorem cell7947_ok : cell7947.linearCheck = true ∨ cell7947.check = true :=
  Or.inl (by decide +kernel)

def cell7948 : QuadraticCell :=
  ⟨24, ![3, 5, 14, 16, 19], ![84, 132, 348, 396, 468], 13089970/10^8, 116017348/10^8⟩
theorem cell7948_ok : cell7948.linearCheck = true ∨ cell7948.check = true :=
  Or.inl (by decide +kernel)

def cell7949 : QuadraticCell :=
  ⟨24, ![3, 5, 14, 16, 20], ![84, 132, 348, 396, 492], 13089970/10^8, 129093223/10^8⟩
theorem cell7949_ok : cell7949.linearCheck = true ∨ cell7949.check = true :=
  Or.inl (by decide +kernel)

def cell7950 : QuadraticCell :=
  ⟨24, ![3, 5, 14, 17, 18], ![84, 132, 348, 420, 444], 13089970/10^8, 124330341/10^8⟩
theorem cell7950_ok : cell7950.linearCheck = true ∨ cell7950.check = true :=
  Or.inl (by decide +kernel)

def cell7951 : QuadraticCell :=
  ⟨24, ![3, 5, 14, 17, 19], ![84, 132, 348, 420, 468], 13089970/10^8, 140782438/10^8⟩
theorem cell7951_ok : cell7951.linearCheck = true ∨ cell7951.check = true :=
  Or.inl (by decide +kernel)

def cell7952 : QuadraticCell :=
  ⟨24, ![3, 5, 14, 17, 20], ![84, 132, 348, 420, 492], 13089970/10^8, 154882191/10^8⟩
theorem cell7952_ok : cell7952.linearCheck = true ∨ cell7952.check = true :=
  Or.inl (by decide +kernel)

def cell7953 : QuadraticCell :=
  ⟨24, ![3, 5, 14, 18, 18], ![84, 132, 348, 444, 444], 13089970/10^8, 145183625/10^8⟩
theorem cell7953_ok : cell7953.linearCheck = true ∨ cell7953.check = true :=
  Or.inl (by decide +kernel)

def cell7954 : QuadraticCell :=
  ⟨24, ![3, 5, 14, 18, 19], ![84, 132, 348, 444, 468], 13089970/10^8, 163574054/10^8⟩
theorem cell7954_ok : cell7954.linearCheck = true ∨ cell7954.check = true :=
  Or.inl (by decide +kernel)

def cell7955 : QuadraticCell :=
  ⟨24, ![3, 5, 15, 15, 20], ![84, 132, 372, 372, 492], 13089970/10^8, 127766432/10^8⟩
theorem cell7955_ok : cell7955.linearCheck = true ∨ cell7955.check = true :=
  Or.inl (by decide +kernel)

def cell7956 : QuadraticCell :=
  ⟨24, ![3, 5, 15, 16, 18], ![84, 132, 372, 396, 444], 13089970/10^8, 127478838/10^8⟩
theorem cell7956_ok : cell7956.linearCheck = true ∨ cell7956.check = true :=
  Or.inl (by decide +kernel)

def cell7957 : QuadraticCell :=
  ⟨24, ![3, 5, 15, 16, 19], ![84, 132, 372, 396, 468], 13089970/10^8, 141822547/10^8⟩
theorem cell7957_ok : cell7957.linearCheck = true ∨ cell7957.check = true :=
  Or.inl (by decide +kernel)

def cell7958 : QuadraticCell :=
  ⟨24, ![3, 5, 15, 16, 20], ![84, 132, 372, 396, 492], 13089970/10^8, 153855230/10^8⟩
theorem cell7958_ok : cell7958.linearCheck = true ∨ cell7958.check = true :=
  Or.inl (by decide +kernel)

def cell7959 : QuadraticCell :=
  ⟨24, ![3, 5, 15, 17, 18], ![84, 132, 372, 420, 444], 13089970/10^8, 150367962/10^8⟩
theorem cell7959_ok : cell7959.linearCheck = true ∨ cell7959.check = true :=
  Or.inl (by decide +kernel)

def cell7960 : QuadraticCell :=
  ⟨24, ![3, 5, 15, 17, 19], ![84, 132, 372, 420, 468], 13089970/10^8, 166293923/10^8⟩
theorem cell7960_ok : cell7960.linearCheck = true ∨ cell7960.check = true :=
  Or.inl (by decide +kernel)

def cell7961 : QuadraticCell :=
  ⟨24, ![3, 5, 15, 17, 20], ![84, 132, 372, 420, 492], 13089970/10^8, 179374549/10^8⟩
theorem cell7961_ok : cell7961.linearCheck = true ∨ cell7961.check = true :=
  Or.inl (by decide +kernel)

def cell7962 : QuadraticCell :=
  ⟨24, ![3, 5, 15, 18, 18], ![84, 132, 372, 444, 444], 13089970/10^8, 170864093/10^8⟩
theorem cell7962_ok : cell7962.linearCheck = true ∨ cell7962.check = true :=
  Or.inl (by decide +kernel)

def cell7963 : QuadraticCell :=
  ⟨24, ![3, 5, 16, 16, 20], ![84, 132, 396, 396, 492], 13089970/10^8, 179948797/10^8⟩
theorem cell7963_ok : cell7963.linearCheck = true ∨ cell7963.check = true :=
  Or.inr (by decide +kernel)

def cell7964 : QuadraticCell :=
  ⟨24, ![3, 6, 6, 8, 10], ![84, 156, 156, 204, 252], 13089970/10^8, 395660406/10^8⟩
theorem cell7964_ok : cell7964.linearCheck = true ∨ cell7964.check = true :=
  Or.inl (by decide +kernel)

def cell7965 : QuadraticCell :=
  ⟨24, ![3, 6, 6, 8, 11], ![84, 156, 156, 204, 276], 13089970/10^8, 370872782/10^8⟩
theorem cell7965_ok : cell7965.linearCheck = true ∨ cell7965.check = true :=
  Or.inl (by decide +kernel)

def cell7966 : QuadraticCell :=
  ⟨24, ![3, 6, 6, 8, 12], ![84, 156, 156, 204, 300], 13089970/10^8, 344832696/10^8⟩
theorem cell7966_ok : cell7966.linearCheck = true ∨ cell7966.check = true :=
  Or.inl (by decide +kernel)

def cell7967 : QuadraticCell :=
  ⟨24, ![3, 6, 6, 8, 13], ![84, 156, 156, 204, 324], 13089970/10^8, 319227413/10^8⟩
theorem cell7967_ok : cell7967.linearCheck = true ∨ cell7967.check = true :=
  Or.inl (by decide +kernel)

def cell7968 : QuadraticCell :=
  ⟨24, ![3, 6, 6, 8, 14], ![84, 156, 156, 204, 348], 13089970/10^8, 296133479/10^8⟩
theorem cell7968_ok : cell7968.linearCheck = true ∨ cell7968.check = true :=
  Or.inr (by decide +kernel)

def cell7969 : QuadraticCell :=
  ⟨24, ![3, 6, 6, 9, 10], ![84, 156, 156, 228, 252], 13089970/10^8, 378576546/10^8⟩
theorem cell7969_ok : cell7969.linearCheck = true ∨ cell7969.check = true :=
  Or.inl (by decide +kernel)

def cell7970 : QuadraticCell :=
  ⟨24, ![3, 6, 6, 9, 11], ![84, 156, 156, 228, 276], 13089970/10^8, 354259833/10^8⟩
theorem cell7970_ok : cell7970.linearCheck = true ∨ cell7970.check = true :=
  Or.inl (by decide +kernel)

def cell7971 : QuadraticCell :=
  ⟨24, ![3, 6, 6, 9, 12], ![84, 156, 156, 228, 300], 13089970/10^8, 328369852/10^8⟩
theorem cell7971_ok : cell7971.linearCheck = true ∨ cell7971.check = true :=
  Or.inl (by decide +kernel)

def cell7972 : QuadraticCell :=
  ⟨24, ![3, 6, 6, 9, 13], ![84, 156, 156, 228, 324], 13089970/10^8, 302497597/10^8⟩
theorem cell7972_ok : cell7972.linearCheck = true ∨ cell7972.check = true :=
  Or.inr (by decide +kernel)

def cell7973 : QuadraticCell :=
  ⟨24, ![3, 6, 6, 10, 10], ![84, 156, 156, 252, 252], 13089970/10^8, 357673746/10^8⟩
theorem cell7973_ok : cell7973.linearCheck = true ∨ cell7973.check = true :=
  Or.inl (by decide +kernel)

def cell7974 : QuadraticCell :=
  ⟨24, ![3, 6, 6, 10, 11], ![84, 156, 156, 252, 276], 13089970/10^8, 333806623/10^8⟩
theorem cell7974_ok : cell7974.linearCheck = true ∨ cell7974.check = true :=
  Or.inl (by decide +kernel)

def cell7975 : QuadraticCell :=
  ⟨24, ![3, 6, 6, 10, 12], ![84, 156, 156, 252, 300], 13089970/10^8, 308113544/10^8⟩
theorem cell7975_ok : cell7975.linearCheck = true ∨ cell7975.check = true :=
  Or.inr (by decide +kernel)

def cell7976 : QuadraticCell :=
  ⟨24, ![3, 6, 6, 11, 11], ![84, 156, 156, 276, 276], 13089970/10^8, 310300147/10^8⟩
theorem cell7976_ok : cell7976.linearCheck = true ∨ cell7976.check = true :=
  Or.inr (by decide +kernel)

def cell7977 : QuadraticCell :=
  ⟨24, ![3, 6, 6, 11, 18], ![84, 156, 156, 276, 444], 13089970/10^8, 197621669/10^8⟩
theorem cell7977_ok : cell7977.linearCheck = true ∨ cell7977.check = true :=
  Or.inr (by decide +kernel)

def cell7978 : QuadraticCell :=
  ⟨24, ![3, 6, 6, 12, 15], ![84, 156, 156, 300, 372], 13089970/10^8, 186949339/10^8⟩
theorem cell7978_ok : cell7978.linearCheck = true ∨ cell7978.check = true :=
  Or.inr (by decide +kernel)

def cell7979 : QuadraticCell :=
  ⟨24, ![3, 6, 6, 12, 18], ![84, 156, 156, 300, 444], 13089970/10^8, 172440737/10^8⟩
theorem cell7979_ok : cell7979.linearCheck = true ∨ cell7979.check = true :=
  Or.inl (by decide +kernel)

def cell7980 : QuadraticCell :=
  ⟨24, ![3, 6, 6, 12, 19], ![84, 156, 156, 300, 468], 13089970/10^8, 187370420/10^8⟩
theorem cell7980_ok : cell7980.linearCheck = true ∨ cell7980.check = true :=
  Or.inr (by decide +kernel)

def cell7981 : QuadraticCell :=
  ⟨24, ![3, 6, 6, 13, 14], ![84, 156, 156, 324, 348], 13089970/10^8, 182264985/10^8⟩
theorem cell7981_ok : cell7981.linearCheck = true ∨ cell7981.check = true :=
  Or.inr (by decide +kernel)

def cell7982 : QuadraticCell :=
  ⟨24, ![3, 6, 6, 13, 15], ![84, 156, 156, 324, 372], 13089970/10^8, 161085691/10^8⟩
theorem cell7982_ok : cell7982.linearCheck = true ∨ cell7982.check = true :=
  Or.inl (by decide +kernel)

def cell7983 : QuadraticCell :=
  ⟨24, ![3, 6, 6, 13, 18], ![84, 156, 156, 324, 444], 13089970/10^8, 150772547/10^8⟩
theorem cell7983_ok : cell7983.linearCheck = true ∨ cell7983.check = true :=
  Or.inl (by decide +kernel)

def cell7984 : QuadraticCell :=
  ⟨24, ![3, 6, 6, 13, 19], ![84, 156, 156, 324, 468], 13089970/10^8, 167643155/10^8⟩
theorem cell7984_ok : cell7984.linearCheck = true ∨ cell7984.check = true :=
  Or.inl (by decide +kernel)

def cell7985 : QuadraticCell :=
  ⟨24, ![3, 6, 6, 13, 20], ![84, 156, 156, 324, 492], 13089970/10^8, 190444329/10^8⟩
theorem cell7985_ok : cell7985.linearCheck = true ∨ cell7985.check = true :=
  Or.inr (by decide +kernel)

def cell7986 : QuadraticCell :=
  ⟨24, ![3, 6, 6, 14, 20], ![84, 156, 156, 348, 492], 13089970/10^8, 180029721/10^8⟩
theorem cell7986_ok : cell7986.linearCheck = true ∨ cell7986.check = true :=
  Or.inr (by decide +kernel)

def cell7987 : QuadraticCell :=
  ⟨24, ![3, 6, 6, 15, 20], ![84, 156, 156, 372, 492], 13089970/10^8, 179758630/10^8⟩
theorem cell7987_ok : cell7987.linearCheck = true ∨ cell7987.check = true :=
  Or.inr (by decide +kernel)

def cell7988 : QuadraticCell :=
  ⟨24, ![3, 6, 6, 16, 18], ![84, 156, 156, 396, 444], 13089970/10^8, 139334660/10^8⟩
theorem cell7988_ok : cell7988.linearCheck = true ∨ cell7988.check = true :=
  Or.inl (by decide +kernel)

def cell7989 : QuadraticCell :=
  ⟨24, ![3, 6, 6, 16, 19], ![84, 156, 156, 396, 468], 13089970/10^8, 163658249/10^8⟩
theorem cell7989_ok : cell7989.linearCheck = true ∨ cell7989.check = true :=
  Or.inl (by decide +kernel)

def cell7990 : QuadraticCell :=
  ⟨24, ![3, 6, 6, 17, 18], ![84, 156, 156, 420, 444], 13089970/10^8, 156388274/10^8⟩
theorem cell7990_ok : cell7990.linearCheck = true ∨ cell7990.check = true :=
  Or.inl (by decide +kernel)

def cell7991 : QuadraticCell :=
  ⟨24, ![3, 6, 6, 17, 19], ![84, 156, 156, 420, 468], 13089970/10^8, 181679749/10^8⟩
theorem cell7991_ok : cell7991.linearCheck = true ∨ cell7991.check = true :=
  Or.inr (by decide +kernel)

def cell7992 : QuadraticCell :=
  ⟨24, ![3, 6, 6, 18, 18], ![84, 156, 156, 444, 444], 13089970/10^8, 179374549/10^8⟩
theorem cell7992_ok : cell7992.linearCheck = true ∨ cell7992.check = true :=
  Or.inl (by decide +kernel)

def cell7993 : QuadraticCell :=
  ⟨24, ![3, 6, 7, 8, 10], ![84, 156, 180, 204, 252], 13089970/10^8, 390922674/10^8⟩
theorem cell7993_ok : cell7993.linearCheck = true ∨ cell7993.check = true :=
  Or.inl (by decide +kernel)

def cell7994 : QuadraticCell :=
  ⟨24, ![3, 6, 7, 8, 11], ![84, 156, 180, 204, 276], 13089970/10^8, 366744440/10^8⟩
theorem cell7994_ok : cell7994.linearCheck = true ∨ cell7994.check = true :=
  Or.inl (by decide +kernel)

def cell7995 : QuadraticCell :=
  ⟨24, ![3, 6, 7, 8, 12], ![84, 156, 180, 204, 300], 13089970/10^8, 340906458/10^8⟩
theorem cell7995_ok : cell7995.linearCheck = true ∨ cell7995.check = true :=
  Or.inl (by decide +kernel)

def cell7996 : QuadraticCell :=
  ⟨24, ![3, 6, 7, 8, 13], ![84, 156, 180, 204, 324], 13089970/10^8, 314982169/10^8⟩
theorem cell7996_ok : cell7996.linearCheck = true ∨ cell7996.check = true :=
  Or.inl (by decide +kernel)

def cell7997 : QuadraticCell :=
  ⟨24, ![3, 6, 7, 9, 10], ![84, 156, 180, 228, 252], 13089970/10^8, 375198542/10^8⟩
theorem cell7997_ok : cell7997.linearCheck = true ∨ cell7997.check = true :=
  Or.inl (by decide +kernel)

def cell7998 : QuadraticCell :=
  ⟨24, ![3, 6, 7, 9, 11], ![84, 156, 180, 228, 276], 13089970/10^8, 351618055/10^8⟩
theorem cell7998_ok : cell7998.linearCheck = true ∨ cell7998.check = true :=
  Or.inl (by decide +kernel)

def cell7999 : QuadraticCell :=
  ⟨24, ![3, 6, 7, 9, 12], ![84, 156, 180, 228, 300], 13089970/10^8, 326059426/10^8⟩
theorem cell7999_ok : cell7999.linearCheck = true ∨ cell7999.check = true :=
  Or.inl (by decide +kernel)

def cell8000 : QuadraticCell :=
  ⟨24, ![3, 6, 7, 9, 13], ![84, 156, 180, 228, 324], 13089970/10^8, 299987976/10^8⟩
theorem cell8000_ok : cell8000.linearCheck = true ∨ cell8000.check = true :=
  Or.inr (by decide +kernel)

def cell8001 : QuadraticCell :=
  ⟨24, ![3, 6, 7, 10, 10], ![84, 156, 180, 252, 252], 13089970/10^8, 355454661/10^8⟩
theorem cell8001_ok : cell8001.linearCheck = true ∨ cell8001.check = true :=
  Or.inl (by decide +kernel)

def cell8002 : QuadraticCell :=
  ⟨24, ![3, 6, 7, 10, 11], ![84, 156, 180, 252, 276], 13089970/10^8, 332454286/10^8⟩
theorem cell8002_ok : cell8002.linearCheck = true ∨ cell8002.check = true :=
  Or.inl (by decide +kernel)

def cell8003 : QuadraticCell :=
  ⟨24, ![3, 6, 7, 10, 12], ![84, 156, 180, 252, 300], 13089970/10^8, 307222571/10^8⟩
theorem cell8003_ok : cell8003.linearCheck = true ∨ cell8003.check = true :=
  Or.inr (by decide +kernel)

def cell8004 : QuadraticCell :=
  ⟨24, ![3, 6, 7, 11, 11], ![84, 156, 180, 276, 276], 13089970/10^8, 309946213/10^8⟩
theorem cell8004_ok : cell8004.linearCheck = true ∨ cell8004.check = true :=
  Or.inr (by decide +kernel)

def cell8005 : QuadraticCell :=
  ⟨24, ![3, 6, 7, 11, 18], ![84, 156, 180, 276, 444], 13089970/10^8, 186259665/10^8⟩
theorem cell8005_ok : cell8005.linearCheck = true ∨ cell8005.check = true :=
  Or.inr (by decide +kernel)

def cell8006 : QuadraticCell :=
  ⟨24, ![3, 6, 7, 12, 15], ![84, 156, 180, 300, 372], 13089970/10^8, 185477243/10^8⟩
theorem cell8006_ok : cell8006.linearCheck = true ∨ cell8006.check = true :=
  Or.inr (by decide +kernel)

def cell8007 : QuadraticCell :=
  ⟨24, ![3, 6, 7, 12, 18], ![84, 156, 180, 300, 444], 13089970/10^8, 160396098/10^8⟩
theorem cell8007_ok : cell8007.linearCheck = true ∨ cell8007.check = true :=
  Or.inl (by decide +kernel)

def cell8008 : QuadraticCell :=
  ⟨24, ![3, 6, 7, 12, 19], ![84, 156, 180, 300, 468], 13089970/10^8, 172440737/10^8⟩
theorem cell8008_ok : cell8008.linearCheck = true ∨ cell8008.check = true :=
  Or.inl (by decide +kernel)

def cell8009 : QuadraticCell :=
  ⟨24, ![3, 6, 7, 12, 20], ![84, 156, 180, 300, 492], 13089970/10^8, 192189645/10^8⟩
theorem cell8009_ok : cell8009.linearCheck = true ∨ cell8009.check = true :=
  Or.inr (by decide +kernel)

def cell8010 : QuadraticCell :=
  ⟨24, ![3, 6, 7, 13, 14], ![84, 156, 180, 324, 348], 13089970/10^8, 182630120/10^8⟩
theorem cell8010_ok : cell8010.linearCheck = true ∨ cell8010.check = true :=
  Or.inr (by decide +kernel)

def cell8011 : QuadraticCell :=
  ⟨24, ![3, 6, 7, 13, 15], ![84, 156, 180, 324, 372], 13089970/10^8, 159374880/10^8⟩
theorem cell8011_ok : cell8011.linearCheck = true ∨ cell8011.check = true :=
  Or.inl (by decide +kernel)

def cell8012 : QuadraticCell :=
  ⟨24, ![3, 6, 7, 13, 18], ![84, 156, 180, 324, 444], 13089970/10^8, 136833700/10^8⟩
theorem cell8012_ok : cell8012.linearCheck = true ∨ cell8012.check = true :=
  Or.inl (by decide +kernel)

def cell8013 : QuadraticCell :=
  ⟨24, ![3, 6, 7, 13, 19], ![84, 156, 180, 324, 468], 13089970/10^8, 150772547/10^8⟩
theorem cell8013_ok : cell8013.linearCheck = true ∨ cell8013.check = true :=
  Or.inl (by decide +kernel)

def cell8014 : QuadraticCell :=
  ⟨24, ![3, 6, 7, 13, 20], ![84, 156, 180, 324, 492], 13089970/10^8, 171990264/10^8⟩
theorem cell8014_ok : cell8014.linearCheck = true ∨ cell8014.check = true :=
  Or.inl (by decide +kernel)

def cell8015 : QuadraticCell :=
  ⟨24, ![3, 6, 7, 14, 20], ![84, 156, 180, 348, 492], 13089970/10^8, 159278207/10^8⟩
theorem cell8015_ok : cell8015.linearCheck = true ∨ cell8015.check = true :=
  Or.inl (by decide +kernel)

def cell8016 : QuadraticCell :=
  ⟨24, ![3, 6, 7, 15, 20], ![84, 156, 180, 372, 492], 13089970/10^8, 156813674/10^8⟩
theorem cell8016_ok : cell8016.linearCheck = true ∨ cell8016.check = true :=
  Or.inl (by decide +kernel)

def cell8017 : QuadraticCell :=
  ⟨24, ![3, 6, 7, 16, 18], ![84, 156, 180, 396, 444], 13089970/10^8, 115789634/10^8⟩
theorem cell8017_ok : cell8017.linearCheck = true ∨ cell8017.check = true :=
  Or.inl (by decide +kernel)

def cell8018 : QuadraticCell :=
  ⟨24, ![3, 6, 7, 16, 19], ![84, 156, 180, 396, 468], 13089970/10^8, 139334660/10^8⟩
theorem cell8018_ok : cell8018.linearCheck = true ∨ cell8018.check = true :=
  Or.inl (by decide +kernel)

def cell8019 : QuadraticCell :=
  ⟨24, ![3, 6, 7, 16, 20], ![84, 156, 180, 396, 492], 13089970/10^8, 165217078/10^8⟩
theorem cell8019_ok : cell8019.linearCheck = true ∨ cell8019.check = true :=
  Or.inl (by decide +kernel)

def cell8020 : QuadraticCell :=
  ⟨24, ![3, 6, 7, 17, 18], ![84, 156, 180, 420, 444], 13089970/10^8, 131415449/10^8⟩
theorem cell8020_ok : cell8020.linearCheck = true ∨ cell8020.check = true :=
  Or.inl (by decide +kernel)

def cell8021 : QuadraticCell :=
  ⟨24, ![3, 6, 7, 17, 19], ![84, 156, 180, 420, 468], 13089970/10^8, 156388274/10^8⟩
theorem cell8021_ok : cell8021.linearCheck = true ∨ cell8021.check = true :=
  Or.inl (by decide +kernel)

def cell8022 : QuadraticCell :=
  ⟨24, ![3, 6, 7, 17, 20], ![84, 156, 180, 420, 492], 13089970/10^8, 182492714/10^8⟩
theorem cell8022_ok : cell8022.linearCheck = true ∨ cell8022.check = true :=
  Or.inr (by decide +kernel)

def cell8023 : QuadraticCell :=
  ⟨24, ![3, 6, 7, 18, 18], ![84, 156, 180, 444, 444], 13089970/10^8, 153855230/10^8⟩
theorem cell8023_ok : cell8023.linearCheck = true ∨ cell8023.check = true :=
  Or.inl (by decide +kernel)

def cell8024 : QuadraticCell :=
  ⟨24, ![3, 6, 7, 18, 19], ![84, 156, 180, 444, 468], 13089970/10^8, 179374549/10^8⟩
theorem cell8024_ok : cell8024.linearCheck = true ∨ cell8024.check = true :=
  Or.inl (by decide +kernel)

def cell8025 : QuadraticCell :=
  ⟨24, ![3, 6, 8, 8, 10], ![84, 156, 204, 204, 252], 13089970/10^8, 381231171/10^8⟩
theorem cell8025_ok : cell8025.linearCheck = true ∨ cell8025.check = true :=
  Or.inl (by decide +kernel)

def cell8026 : QuadraticCell :=
  ⟨24, ![3, 6, 8, 8, 11], ![84, 156, 204, 204, 276], 13089970/10^8, 357745602/10^8⟩
theorem cell8026_ok : cell8026.linearCheck = true ∨ cell8026.check = true :=
  Or.inl (by decide +kernel)

def cell8027 : QuadraticCell :=
  ⟨24, ![3, 6, 8, 8, 12], ![84, 156, 204, 204, 300], 13089970/10^8, 332233545/10^8⟩
theorem cell8027_ok : cell8027.linearCheck = true ∨ cell8027.check = true :=
  Or.inl (by decide +kernel)

def cell8028 : QuadraticCell :=
  ⟨24, ![3, 6, 8, 8, 13], ![84, 156, 204, 204, 324], 13089970/10^8, 306151014/10^8⟩
theorem cell8028_ok : cell8028.linearCheck = true ∨ cell8028.check = true :=
  Or.inr (by decide +kernel)

def cell8029 : QuadraticCell :=
  ⟨24, ![3, 6, 8, 9, 10], ![84, 156, 204, 228, 252], 13089970/10^8, 366888456/10^8⟩
theorem cell8029_ok : cell8029.linearCheck = true ∨ cell8029.check = true :=
  Or.inl (by decide +kernel)

def cell8030 : QuadraticCell :=
  ⟨24, ![3, 6, 8, 9, 11], ![84, 156, 204, 228, 276], 13089970/10^8, 344139817/10^8⟩
theorem cell8030_ok : cell8030.linearCheck = true ∨ cell8030.check = true :=
  Or.inl (by decide +kernel)

def cell8031 : QuadraticCell :=
  ⟨24, ![3, 6, 8, 9, 12], ![84, 156, 204, 228, 300], 13089970/10^8, 319050449/10^8⟩
theorem cell8031_ok : cell8031.linearCheck = true ∨ cell8031.check = true :=
  Or.inl (by decide +kernel)

def cell8032 : QuadraticCell :=
  ⟨24, ![3, 6, 8, 10, 10], ![84, 156, 204, 252, 252], 13089970/10^8, 348369880/10^8⟩
theorem cell8032_ok : cell8032.linearCheck = true ∨ cell8032.check = true :=
  Or.inl (by decide +kernel)

def cell8033 : QuadraticCell :=
  ⟨24, ![3, 6, 8, 10, 11], ![84, 156, 204, 252, 276], 13089970/10^8, 326348239/10^8⟩
theorem cell8033_ok : cell8033.linearCheck = true ∨ cell8033.check = true :=
  Or.inl (by decide +kernel)

def cell8034 : QuadraticCell :=
  ⟨24, ![3, 6, 8, 10, 17], ![84, 156, 204, 252, 420], 13089970/10^8, 197805390/10^8⟩
theorem cell8034_ok : cell8034.linearCheck = true ∨ cell8034.check = true :=
  Or.inr (by decide +kernel)

def cell8035 : QuadraticCell :=
  ⟨24, ![3, 6, 8, 10, 18], ![84, 156, 204, 252, 444], 13089970/10^8, 197086066/10^8⟩
theorem cell8035_ok : cell8035.linearCheck = true ∨ cell8035.check = true :=
  Or.inr (by decide +kernel)

def cell8036 : QuadraticCell :=
  ⟨24, ![3, 6, 8, 11, 11], ![84, 156, 204, 276, 276], 13089970/10^8, 304971702/10^8⟩
theorem cell8036_ok : cell8036.linearCheck = true ∨ cell8036.check = true :=
  Or.inr (by decide +kernel)

def cell8037 : QuadraticCell :=
  ⟨24, ![3, 6, 8, 11, 16], ![84, 156, 204, 276, 396], 13089970/10^8, 185477243/10^8⟩
theorem cell8037_ok : cell8037.linearCheck = true ∨ cell8037.check = true :=
  Or.inr (by decide +kernel)

def cell8038 : QuadraticCell :=
  ⟨24, ![3, 6, 8, 11, 17], ![84, 156, 204, 276, 420], 13089970/10^8, 173569686/10^8⟩
theorem cell8038_ok : cell8038.linearCheck = true ∨ cell8038.check = true :=
  Or.inl (by decide +kernel)

def cell8039 : QuadraticCell :=
  ⟨24, ![3, 6, 8, 11, 18], ![84, 156, 204, 276, 444], 13089970/10^8, 171725419/10^8⟩
theorem cell8039_ok : cell8039.linearCheck = true ∨ cell8039.check = true :=
  Or.inl (by decide +kernel)

def cell8040 : QuadraticCell :=
  ⟨24, ![3, 6, 8, 11, 19], ![84, 156, 204, 276, 468], 13089970/10^8, 180373933/10^8⟩
theorem cell8040_ok : cell8040.linearCheck = true ∨ cell8040.check = true :=
  Or.inr (by decide +kernel)

def cell8041 : QuadraticCell :=
  ⟨24, ![3, 6, 8, 12, 15], ![84, 156, 204, 300, 372], 13089970/10^8, 180847611/10^8⟩
theorem cell8041_ok : cell8041.linearCheck = true ∨ cell8041.check = true :=
  Or.inr (by decide +kernel)

def cell8042 : QuadraticCell :=
  ⟨24, ![3, 6, 8, 12, 20], ![84, 156, 204, 300, 492], 13089970/10^8, 172440737/10^8⟩
theorem cell8042_ok : cell8042.linearCheck = true ∨ cell8042.check = true :=
  Or.inl (by decide +kernel)

def cell8043 : QuadraticCell :=
  ⟨24, ![3, 6, 8, 13, 14], ![84, 156, 204, 324, 348], 13089970/10^8, 179898125/10^8⟩
theorem cell8043_ok : cell8043.linearCheck = true ∨ cell8043.check = true :=
  Or.inr (by decide +kernel)

def cell8044 : QuadraticCell :=
  ⟨24, ![3, 6, 8, 13, 15], ![84, 156, 204, 324, 372], 13089970/10^8, 155103724/10^8⟩
theorem cell8044_ok : cell8044.linearCheck = true ∨ cell8044.check = true :=
  Or.inl (by decide +kernel)

def cell8045 : QuadraticCell :=
  ⟨24, ![3, 6, 8, 13, 20], ![84, 156, 204, 324, 492], 13089970/10^8, 150772547/10^8⟩
theorem cell8045_ok : cell8045.linearCheck = true ∨ cell8045.check = true :=
  Or.inl (by decide +kernel)

def cell8046 : QuadraticCell :=
  ⟨24, ![3, 6, 8, 16, 20], ![84, 156, 204, 396, 492], 13089970/10^8, 139334660/10^8⟩
theorem cell8046_ok : cell8046.linearCheck = true ∨ cell8046.check = true :=
  Or.inl (by decide +kernel)

def cell8047 : QuadraticCell :=
  ⟨24, ![3, 6, 8, 17, 20], ![84, 156, 204, 420, 492], 13089970/10^8, 156388274/10^8⟩
theorem cell8047_ok : cell8047.linearCheck = true ∨ cell8047.check = true :=
  Or.inl (by decide +kernel)

def cell8048 : QuadraticCell :=
  ⟨24, ![3, 6, 8, 18, 18], ![84, 156, 204, 444, 444], 13089970/10^8, 127766432/10^8⟩
theorem cell8048_ok : cell8048.linearCheck = true ∨ cell8048.check = true :=
  Or.inl (by decide +kernel)

def cell8049 : QuadraticCell :=
  ⟨24, ![3, 6, 8, 18, 19], ![84, 156, 204, 444, 468], 13089970/10^8, 153334709/10^8⟩
theorem cell8049_ok : cell8049.linearCheck = true ∨ cell8049.check = true :=
  Or.inl (by decide +kernel)

def cell8050 : QuadraticCell :=
  ⟨24, ![3, 6, 8, 19, 19], ![84, 156, 204, 468, 468], 13089970/10^8, 179058013/10^8⟩
theorem cell8050_ok : cell8050.linearCheck = true ∨ cell8050.check = true :=
  Or.inl (by decide +kernel)

def cell8051 : QuadraticCell :=
  ⟨24, ![3, 6, 9, 9, 10], ![84, 156, 228, 228, 252], 13089970/10^8, 353892695/10^8⟩
theorem cell8051_ok : cell8051.linearCheck = true ∨ cell8051.check = true :=
  Or.inl (by decide +kernel)

def cell8052 : QuadraticCell :=
  ⟨24, ![3, 6, 9, 9, 11], ![84, 156, 228, 228, 276], 13089970/10^8, 332032345/10^8⟩
theorem cell8052_ok : cell8052.linearCheck = true ∨ cell8052.check = true :=
  Or.inl (by decide +kernel)

def cell8053 : QuadraticCell :=
  ⟨24, ![3, 6, 9, 9, 12], ![84, 156, 228, 228, 300], 13089970/10^8, 307522709/10^8⟩
theorem cell8053_ok : cell8053.linearCheck = true ∨ cell8053.check = true :=
  Or.inr (by decide +kernel)

def cell8054 : QuadraticCell :=
  ⟨24, ![3, 6, 9, 9, 17], ![84, 156, 228, 228, 420], 13089970/10^8, 202502913/10^8⟩
theorem cell8054_ok : cell8054.linearCheck = true ∨ cell8054.check = true :=
  Or.inr (by decide +kernel)

def cell8055 : QuadraticCell :=
  ⟨24, ![3, 6, 9, 9, 18], ![84, 156, 228, 228, 444], 13089970/10^8, 201099715/10^8⟩
theorem cell8055_ok : cell8055.linearCheck = true ∨ cell8055.check = true :=
  Or.inr (by decide +kernel)

def cell8056 : QuadraticCell :=
  ⟨24, ![3, 6, 9, 10, 10], ![84, 156, 228, 252, 252], 13089970/10^8, 336616991/10^8⟩
theorem cell8056_ok : cell8056.linearCheck = true ∨ cell8056.check = true :=
  Or.inl (by decide +kernel)

def cell8057 : QuadraticCell :=
  ⟨24, ![3, 6, 9, 10, 11], ![84, 156, 228, 252, 276], 13089970/10^8, 315646895/10^8⟩
theorem cell8057_ok : cell8057.linearCheck = true ∨ cell8057.check = true :=
  Or.inl (by decide +kernel)

def cell8058 : QuadraticCell :=
  ⟨24, ![3, 6, 9, 10, 16], ![84, 156, 228, 252, 396], 13089970/10^8, 195390327/10^8⟩
theorem cell8058_ok : cell8058.linearCheck = true ∨ cell8058.check = true :=
  Or.inr (by decide +kernel)

def cell8059 : QuadraticCell :=
  ⟨24, ![3, 6, 9, 10, 17], ![84, 156, 228, 252, 420], 13089970/10^8, 182264985/10^8⟩
theorem cell8059_ok : cell8059.linearCheck = true ∨ cell8059.check = true :=
  Or.inr (by decide +kernel)

def cell8060 : QuadraticCell :=
  ⟨24, ![3, 6, 9, 10, 18], ![84, 156, 228, 252, 444], 13089970/10^8, 178809135/10^8⟩
theorem cell8060_ok : cell8060.linearCheck = true ∨ cell8060.check = true :=
  Or.inl (by decide +kernel)

def cell8061 : QuadraticCell :=
  ⟨24, ![3, 6, 9, 10, 19], ![84, 156, 228, 252, 468], 13089970/10^8, 185792795/10^8⟩
theorem cell8061_ok : cell8061.linearCheck = true ∨ cell8061.check = true :=
  Or.inr (by decide +kernel)

def cell8062 : QuadraticCell :=
  ⟨24, ![3, 6, 9, 11, 16], ![84, 156, 228, 276, 396], 13089970/10^8, 174233199/10^8⟩
theorem cell8062_ok : cell8062.linearCheck = true ∨ cell8062.check = true :=
  Or.inl (by decide +kernel)

def cell8063 : QuadraticCell :=
  ⟨24, ![3, 6, 9, 11, 17], ![84, 156, 228, 276, 420], 13089970/10^8, 159374880/10^8⟩
theorem cell8063_ok : cell8063.linearCheck = true ∨ cell8063.check = true :=
  Or.inl (by decide +kernel)

def part0 : List QuadraticCell := [cell7680, cell7681, cell7682, cell7683, cell7684, cell7685, cell7686, cell7687, cell7688, cell7689, cell7690, cell7691]
theorem part0_ok (c : QuadraticCell) (h : c ∈ part0) : c.linearCheck = true ∨ c.check = true := by
  simp only [part0, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell7680_ok
  · exact cell7681_ok
  · exact cell7682_ok
  · exact cell7683_ok
  · exact cell7684_ok
  · exact cell7685_ok
  · exact cell7686_ok
  · exact cell7687_ok
  · exact cell7688_ok
  · exact cell7689_ok
  · exact cell7690_ok
  · exact cell7691_ok

def part1 : List QuadraticCell := [cell7692, cell7693, cell7694, cell7695, cell7696, cell7697, cell7698, cell7699, cell7700, cell7701, cell7702, cell7703]
theorem part1_ok (c : QuadraticCell) (h : c ∈ part1) : c.linearCheck = true ∨ c.check = true := by
  simp only [part1, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell7692_ok
  · exact cell7693_ok
  · exact cell7694_ok
  · exact cell7695_ok
  · exact cell7696_ok
  · exact cell7697_ok
  · exact cell7698_ok
  · exact cell7699_ok
  · exact cell7700_ok
  · exact cell7701_ok
  · exact cell7702_ok
  · exact cell7703_ok

def part2 : List QuadraticCell := [cell7704, cell7705, cell7706, cell7707, cell7708, cell7709, cell7710, cell7711, cell7712, cell7713, cell7714, cell7715]
theorem part2_ok (c : QuadraticCell) (h : c ∈ part2) : c.linearCheck = true ∨ c.check = true := by
  simp only [part2, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell7704_ok
  · exact cell7705_ok
  · exact cell7706_ok
  · exact cell7707_ok
  · exact cell7708_ok
  · exact cell7709_ok
  · exact cell7710_ok
  · exact cell7711_ok
  · exact cell7712_ok
  · exact cell7713_ok
  · exact cell7714_ok
  · exact cell7715_ok

def part3 : List QuadraticCell := [cell7716, cell7717, cell7718, cell7719, cell7720, cell7721, cell7722, cell7723, cell7724, cell7725, cell7726, cell7727]
theorem part3_ok (c : QuadraticCell) (h : c ∈ part3) : c.linearCheck = true ∨ c.check = true := by
  simp only [part3, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell7716_ok
  · exact cell7717_ok
  · exact cell7718_ok
  · exact cell7719_ok
  · exact cell7720_ok
  · exact cell7721_ok
  · exact cell7722_ok
  · exact cell7723_ok
  · exact cell7724_ok
  · exact cell7725_ok
  · exact cell7726_ok
  · exact cell7727_ok

def part4 : List QuadraticCell := [cell7728, cell7729, cell7730, cell7731, cell7732, cell7733, cell7734, cell7735, cell7736, cell7737, cell7738, cell7739]
theorem part4_ok (c : QuadraticCell) (h : c ∈ part4) : c.linearCheck = true ∨ c.check = true := by
  simp only [part4, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell7728_ok
  · exact cell7729_ok
  · exact cell7730_ok
  · exact cell7731_ok
  · exact cell7732_ok
  · exact cell7733_ok
  · exact cell7734_ok
  · exact cell7735_ok
  · exact cell7736_ok
  · exact cell7737_ok
  · exact cell7738_ok
  · exact cell7739_ok

def part5 : List QuadraticCell := [cell7740, cell7741, cell7742, cell7743, cell7744, cell7745, cell7746, cell7747, cell7748, cell7749, cell7750, cell7751]
theorem part5_ok (c : QuadraticCell) (h : c ∈ part5) : c.linearCheck = true ∨ c.check = true := by
  simp only [part5, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell7740_ok
  · exact cell7741_ok
  · exact cell7742_ok
  · exact cell7743_ok
  · exact cell7744_ok
  · exact cell7745_ok
  · exact cell7746_ok
  · exact cell7747_ok
  · exact cell7748_ok
  · exact cell7749_ok
  · exact cell7750_ok
  · exact cell7751_ok

def part6 : List QuadraticCell := [cell7752, cell7753, cell7754, cell7755, cell7756, cell7757, cell7758, cell7759, cell7760, cell7761, cell7762, cell7763]
theorem part6_ok (c : QuadraticCell) (h : c ∈ part6) : c.linearCheck = true ∨ c.check = true := by
  simp only [part6, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell7752_ok
  · exact cell7753_ok
  · exact cell7754_ok
  · exact cell7755_ok
  · exact cell7756_ok
  · exact cell7757_ok
  · exact cell7758_ok
  · exact cell7759_ok
  · exact cell7760_ok
  · exact cell7761_ok
  · exact cell7762_ok
  · exact cell7763_ok

def part7 : List QuadraticCell := [cell7764, cell7765, cell7766, cell7767, cell7768, cell7769, cell7770, cell7771, cell7772, cell7773, cell7774, cell7775]
theorem part7_ok (c : QuadraticCell) (h : c ∈ part7) : c.linearCheck = true ∨ c.check = true := by
  simp only [part7, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell7764_ok
  · exact cell7765_ok
  · exact cell7766_ok
  · exact cell7767_ok
  · exact cell7768_ok
  · exact cell7769_ok
  · exact cell7770_ok
  · exact cell7771_ok
  · exact cell7772_ok
  · exact cell7773_ok
  · exact cell7774_ok
  · exact cell7775_ok

def part8 : List QuadraticCell := [cell7776, cell7777, cell7778, cell7779, cell7780, cell7781, cell7782, cell7783, cell7784, cell7785, cell7786, cell7787]
theorem part8_ok (c : QuadraticCell) (h : c ∈ part8) : c.linearCheck = true ∨ c.check = true := by
  simp only [part8, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell7776_ok
  · exact cell7777_ok
  · exact cell7778_ok
  · exact cell7779_ok
  · exact cell7780_ok
  · exact cell7781_ok
  · exact cell7782_ok
  · exact cell7783_ok
  · exact cell7784_ok
  · exact cell7785_ok
  · exact cell7786_ok
  · exact cell7787_ok

def part9 : List QuadraticCell := [cell7788, cell7789, cell7790, cell7791, cell7792, cell7793, cell7794, cell7795, cell7796, cell7797, cell7798, cell7799]
theorem part9_ok (c : QuadraticCell) (h : c ∈ part9) : c.linearCheck = true ∨ c.check = true := by
  simp only [part9, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell7788_ok
  · exact cell7789_ok
  · exact cell7790_ok
  · exact cell7791_ok
  · exact cell7792_ok
  · exact cell7793_ok
  · exact cell7794_ok
  · exact cell7795_ok
  · exact cell7796_ok
  · exact cell7797_ok
  · exact cell7798_ok
  · exact cell7799_ok

def part10 : List QuadraticCell := [cell7800, cell7801, cell7802, cell7803, cell7804, cell7805, cell7806, cell7807, cell7808, cell7809, cell7810, cell7811]
theorem part10_ok (c : QuadraticCell) (h : c ∈ part10) : c.linearCheck = true ∨ c.check = true := by
  simp only [part10, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell7800_ok
  · exact cell7801_ok
  · exact cell7802_ok
  · exact cell7803_ok
  · exact cell7804_ok
  · exact cell7805_ok
  · exact cell7806_ok
  · exact cell7807_ok
  · exact cell7808_ok
  · exact cell7809_ok
  · exact cell7810_ok
  · exact cell7811_ok

def part11 : List QuadraticCell := [cell7812, cell7813, cell7814, cell7815, cell7816, cell7817, cell7818, cell7819, cell7820, cell7821, cell7822, cell7823]
theorem part11_ok (c : QuadraticCell) (h : c ∈ part11) : c.linearCheck = true ∨ c.check = true := by
  simp only [part11, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell7812_ok
  · exact cell7813_ok
  · exact cell7814_ok
  · exact cell7815_ok
  · exact cell7816_ok
  · exact cell7817_ok
  · exact cell7818_ok
  · exact cell7819_ok
  · exact cell7820_ok
  · exact cell7821_ok
  · exact cell7822_ok
  · exact cell7823_ok

def part12 : List QuadraticCell := [cell7824, cell7825, cell7826, cell7827, cell7828, cell7829, cell7830, cell7831, cell7832, cell7833, cell7834, cell7835]
theorem part12_ok (c : QuadraticCell) (h : c ∈ part12) : c.linearCheck = true ∨ c.check = true := by
  simp only [part12, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell7824_ok
  · exact cell7825_ok
  · exact cell7826_ok
  · exact cell7827_ok
  · exact cell7828_ok
  · exact cell7829_ok
  · exact cell7830_ok
  · exact cell7831_ok
  · exact cell7832_ok
  · exact cell7833_ok
  · exact cell7834_ok
  · exact cell7835_ok

def part13 : List QuadraticCell := [cell7836, cell7837, cell7838, cell7839, cell7840, cell7841, cell7842, cell7843, cell7844, cell7845, cell7846, cell7847]
theorem part13_ok (c : QuadraticCell) (h : c ∈ part13) : c.linearCheck = true ∨ c.check = true := by
  simp only [part13, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell7836_ok
  · exact cell7837_ok
  · exact cell7838_ok
  · exact cell7839_ok
  · exact cell7840_ok
  · exact cell7841_ok
  · exact cell7842_ok
  · exact cell7843_ok
  · exact cell7844_ok
  · exact cell7845_ok
  · exact cell7846_ok
  · exact cell7847_ok

def part14 : List QuadraticCell := [cell7848, cell7849, cell7850, cell7851, cell7852, cell7853, cell7854, cell7855, cell7856, cell7857, cell7858, cell7859]
theorem part14_ok (c : QuadraticCell) (h : c ∈ part14) : c.linearCheck = true ∨ c.check = true := by
  simp only [part14, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell7848_ok
  · exact cell7849_ok
  · exact cell7850_ok
  · exact cell7851_ok
  · exact cell7852_ok
  · exact cell7853_ok
  · exact cell7854_ok
  · exact cell7855_ok
  · exact cell7856_ok
  · exact cell7857_ok
  · exact cell7858_ok
  · exact cell7859_ok

def part15 : List QuadraticCell := [cell7860, cell7861, cell7862, cell7863, cell7864, cell7865, cell7866, cell7867, cell7868, cell7869, cell7870, cell7871]
theorem part15_ok (c : QuadraticCell) (h : c ∈ part15) : c.linearCheck = true ∨ c.check = true := by
  simp only [part15, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell7860_ok
  · exact cell7861_ok
  · exact cell7862_ok
  · exact cell7863_ok
  · exact cell7864_ok
  · exact cell7865_ok
  · exact cell7866_ok
  · exact cell7867_ok
  · exact cell7868_ok
  · exact cell7869_ok
  · exact cell7870_ok
  · exact cell7871_ok

def part16 : List QuadraticCell := [cell7872, cell7873, cell7874, cell7875, cell7876, cell7877, cell7878, cell7879, cell7880, cell7881, cell7882, cell7883]
theorem part16_ok (c : QuadraticCell) (h : c ∈ part16) : c.linearCheck = true ∨ c.check = true := by
  simp only [part16, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell7872_ok
  · exact cell7873_ok
  · exact cell7874_ok
  · exact cell7875_ok
  · exact cell7876_ok
  · exact cell7877_ok
  · exact cell7878_ok
  · exact cell7879_ok
  · exact cell7880_ok
  · exact cell7881_ok
  · exact cell7882_ok
  · exact cell7883_ok

def part17 : List QuadraticCell := [cell7884, cell7885, cell7886, cell7887, cell7888, cell7889, cell7890, cell7891, cell7892, cell7893, cell7894, cell7895]
theorem part17_ok (c : QuadraticCell) (h : c ∈ part17) : c.linearCheck = true ∨ c.check = true := by
  simp only [part17, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell7884_ok
  · exact cell7885_ok
  · exact cell7886_ok
  · exact cell7887_ok
  · exact cell7888_ok
  · exact cell7889_ok
  · exact cell7890_ok
  · exact cell7891_ok
  · exact cell7892_ok
  · exact cell7893_ok
  · exact cell7894_ok
  · exact cell7895_ok

def part18 : List QuadraticCell := [cell7896, cell7897, cell7898, cell7899, cell7900, cell7901, cell7902, cell7903, cell7904, cell7905, cell7906, cell7907]
theorem part18_ok (c : QuadraticCell) (h : c ∈ part18) : c.linearCheck = true ∨ c.check = true := by
  simp only [part18, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell7896_ok
  · exact cell7897_ok
  · exact cell7898_ok
  · exact cell7899_ok
  · exact cell7900_ok
  · exact cell7901_ok
  · exact cell7902_ok
  · exact cell7903_ok
  · exact cell7904_ok
  · exact cell7905_ok
  · exact cell7906_ok
  · exact cell7907_ok

def part19 : List QuadraticCell := [cell7908, cell7909, cell7910, cell7911, cell7912, cell7913, cell7914, cell7915, cell7916, cell7917, cell7918, cell7919]
theorem part19_ok (c : QuadraticCell) (h : c ∈ part19) : c.linearCheck = true ∨ c.check = true := by
  simp only [part19, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell7908_ok
  · exact cell7909_ok
  · exact cell7910_ok
  · exact cell7911_ok
  · exact cell7912_ok
  · exact cell7913_ok
  · exact cell7914_ok
  · exact cell7915_ok
  · exact cell7916_ok
  · exact cell7917_ok
  · exact cell7918_ok
  · exact cell7919_ok

def part20 : List QuadraticCell := [cell7920, cell7921, cell7922, cell7923, cell7924, cell7925, cell7926, cell7927, cell7928, cell7929, cell7930, cell7931]
theorem part20_ok (c : QuadraticCell) (h : c ∈ part20) : c.linearCheck = true ∨ c.check = true := by
  simp only [part20, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell7920_ok
  · exact cell7921_ok
  · exact cell7922_ok
  · exact cell7923_ok
  · exact cell7924_ok
  · exact cell7925_ok
  · exact cell7926_ok
  · exact cell7927_ok
  · exact cell7928_ok
  · exact cell7929_ok
  · exact cell7930_ok
  · exact cell7931_ok

def part21 : List QuadraticCell := [cell7932, cell7933, cell7934, cell7935, cell7936, cell7937, cell7938, cell7939, cell7940, cell7941, cell7942, cell7943]
theorem part21_ok (c : QuadraticCell) (h : c ∈ part21) : c.linearCheck = true ∨ c.check = true := by
  simp only [part21, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell7932_ok
  · exact cell7933_ok
  · exact cell7934_ok
  · exact cell7935_ok
  · exact cell7936_ok
  · exact cell7937_ok
  · exact cell7938_ok
  · exact cell7939_ok
  · exact cell7940_ok
  · exact cell7941_ok
  · exact cell7942_ok
  · exact cell7943_ok

def part22 : List QuadraticCell := [cell7944, cell7945, cell7946, cell7947, cell7948, cell7949, cell7950, cell7951, cell7952, cell7953, cell7954, cell7955]
theorem part22_ok (c : QuadraticCell) (h : c ∈ part22) : c.linearCheck = true ∨ c.check = true := by
  simp only [part22, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell7944_ok
  · exact cell7945_ok
  · exact cell7946_ok
  · exact cell7947_ok
  · exact cell7948_ok
  · exact cell7949_ok
  · exact cell7950_ok
  · exact cell7951_ok
  · exact cell7952_ok
  · exact cell7953_ok
  · exact cell7954_ok
  · exact cell7955_ok

def part23 : List QuadraticCell := [cell7956, cell7957, cell7958, cell7959, cell7960, cell7961, cell7962, cell7963, cell7964, cell7965, cell7966, cell7967]
theorem part23_ok (c : QuadraticCell) (h : c ∈ part23) : c.linearCheck = true ∨ c.check = true := by
  simp only [part23, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell7956_ok
  · exact cell7957_ok
  · exact cell7958_ok
  · exact cell7959_ok
  · exact cell7960_ok
  · exact cell7961_ok
  · exact cell7962_ok
  · exact cell7963_ok
  · exact cell7964_ok
  · exact cell7965_ok
  · exact cell7966_ok
  · exact cell7967_ok

def part24 : List QuadraticCell := [cell7968, cell7969, cell7970, cell7971, cell7972, cell7973, cell7974, cell7975, cell7976, cell7977, cell7978, cell7979]
theorem part24_ok (c : QuadraticCell) (h : c ∈ part24) : c.linearCheck = true ∨ c.check = true := by
  simp only [part24, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell7968_ok
  · exact cell7969_ok
  · exact cell7970_ok
  · exact cell7971_ok
  · exact cell7972_ok
  · exact cell7973_ok
  · exact cell7974_ok
  · exact cell7975_ok
  · exact cell7976_ok
  · exact cell7977_ok
  · exact cell7978_ok
  · exact cell7979_ok

def part25 : List QuadraticCell := [cell7980, cell7981, cell7982, cell7983, cell7984, cell7985, cell7986, cell7987, cell7988, cell7989, cell7990, cell7991]
theorem part25_ok (c : QuadraticCell) (h : c ∈ part25) : c.linearCheck = true ∨ c.check = true := by
  simp only [part25, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell7980_ok
  · exact cell7981_ok
  · exact cell7982_ok
  · exact cell7983_ok
  · exact cell7984_ok
  · exact cell7985_ok
  · exact cell7986_ok
  · exact cell7987_ok
  · exact cell7988_ok
  · exact cell7989_ok
  · exact cell7990_ok
  · exact cell7991_ok

def part26 : List QuadraticCell := [cell7992, cell7993, cell7994, cell7995, cell7996, cell7997, cell7998, cell7999, cell8000, cell8001, cell8002, cell8003]
theorem part26_ok (c : QuadraticCell) (h : c ∈ part26) : c.linearCheck = true ∨ c.check = true := by
  simp only [part26, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell7992_ok
  · exact cell7993_ok
  · exact cell7994_ok
  · exact cell7995_ok
  · exact cell7996_ok
  · exact cell7997_ok
  · exact cell7998_ok
  · exact cell7999_ok
  · exact cell8000_ok
  · exact cell8001_ok
  · exact cell8002_ok
  · exact cell8003_ok

def part27 : List QuadraticCell := [cell8004, cell8005, cell8006, cell8007, cell8008, cell8009, cell8010, cell8011, cell8012, cell8013, cell8014, cell8015]
theorem part27_ok (c : QuadraticCell) (h : c ∈ part27) : c.linearCheck = true ∨ c.check = true := by
  simp only [part27, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell8004_ok
  · exact cell8005_ok
  · exact cell8006_ok
  · exact cell8007_ok
  · exact cell8008_ok
  · exact cell8009_ok
  · exact cell8010_ok
  · exact cell8011_ok
  · exact cell8012_ok
  · exact cell8013_ok
  · exact cell8014_ok
  · exact cell8015_ok

def part28 : List QuadraticCell := [cell8016, cell8017, cell8018, cell8019, cell8020, cell8021, cell8022, cell8023, cell8024, cell8025, cell8026, cell8027]
theorem part28_ok (c : QuadraticCell) (h : c ∈ part28) : c.linearCheck = true ∨ c.check = true := by
  simp only [part28, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell8016_ok
  · exact cell8017_ok
  · exact cell8018_ok
  · exact cell8019_ok
  · exact cell8020_ok
  · exact cell8021_ok
  · exact cell8022_ok
  · exact cell8023_ok
  · exact cell8024_ok
  · exact cell8025_ok
  · exact cell8026_ok
  · exact cell8027_ok

def part29 : List QuadraticCell := [cell8028, cell8029, cell8030, cell8031, cell8032, cell8033, cell8034, cell8035, cell8036, cell8037, cell8038, cell8039]
theorem part29_ok (c : QuadraticCell) (h : c ∈ part29) : c.linearCheck = true ∨ c.check = true := by
  simp only [part29, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell8028_ok
  · exact cell8029_ok
  · exact cell8030_ok
  · exact cell8031_ok
  · exact cell8032_ok
  · exact cell8033_ok
  · exact cell8034_ok
  · exact cell8035_ok
  · exact cell8036_ok
  · exact cell8037_ok
  · exact cell8038_ok
  · exact cell8039_ok

def part30 : List QuadraticCell := [cell8040, cell8041, cell8042, cell8043, cell8044, cell8045, cell8046, cell8047, cell8048, cell8049, cell8050, cell8051]
theorem part30_ok (c : QuadraticCell) (h : c ∈ part30) : c.linearCheck = true ∨ c.check = true := by
  simp only [part30, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell8040_ok
  · exact cell8041_ok
  · exact cell8042_ok
  · exact cell8043_ok
  · exact cell8044_ok
  · exact cell8045_ok
  · exact cell8046_ok
  · exact cell8047_ok
  · exact cell8048_ok
  · exact cell8049_ok
  · exact cell8050_ok
  · exact cell8051_ok

def part31 : List QuadraticCell := [cell8052, cell8053, cell8054, cell8055, cell8056, cell8057, cell8058, cell8059, cell8060, cell8061, cell8062, cell8063]
theorem part31_ok (c : QuadraticCell) (h : c ∈ part31) : c.linearCheck = true ∨ c.check = true := by
  simp only [part31, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell8052_ok
  · exact cell8053_ok
  · exact cell8054_ok
  · exact cell8055_ok
  · exact cell8056_ok
  · exact cell8057_ok
  · exact cell8058_ok
  · exact cell8059_ok
  · exact cell8060_ok
  · exact cell8061_ok
  · exact cell8062_ok
  · exact cell8063_ok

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
end Profiles24_7680_8064
end QatlibOpenQuestions.MUB6.TaoPhaseGrid

#print axioms QatlibOpenQuestions.MUB6.TaoPhaseGrid.Profiles24_7680_8064.all_physical
