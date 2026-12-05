module

public import QatlibOpenQuestions.OpenQuestions.MUB6.TaoLinearCells
import Lean.Util.CollectAxioms

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace QatlibOpenQuestions.MUB6.TaoPhaseGrid
namespace Profiles24_2688_3072

def cell2688 : QuadraticCell :=
  ⟨24, ![0, 10, 12, 12, 17], ![12, 252, 300, 300, 420], 13089970/10^8, 128076135/10^8⟩
theorem cell2688_ok : cell2688.linearCheck = true ∨ cell2688.check = true :=
  Or.inl (by decide +kernel)

def cell2689 : QuadraticCell :=
  ⟨24, ![0, 10, 12, 13, 13], ![12, 252, 300, 324, 324], 13089970/10^8, 181249825/10^8⟩
theorem cell2689_ok : cell2689.linearCheck = true ∨ cell2689.check = true :=
  Or.inr (by decide +kernel)

def cell2690 : QuadraticCell :=
  ⟨24, ![0, 10, 12, 13, 14], ![12, 252, 300, 324, 348], 13089970/10^8, 175038293/10^8⟩
theorem cell2690_ok : cell2690.linearCheck = true ∨ cell2690.check = true :=
  Or.inl (by decide +kernel)

def cell2691 : QuadraticCell :=
  ⟨24, ![0, 10, 12, 13, 15], ![12, 252, 300, 324, 372], 13089970/10^8, 165857212/10^8⟩
theorem cell2691_ok : cell2691.linearCheck = true ∨ cell2691.check = true :=
  Or.inl (by decide +kernel)

def cell2692 : QuadraticCell :=
  ⟨24, ![0, 10, 12, 13, 16], ![12, 252, 300, 324, 396], 13089970/10^8, 153868194/10^8⟩
theorem cell2692_ok : cell2692.linearCheck = true ∨ cell2692.check = true :=
  Or.inl (by decide +kernel)

def cell2693 : QuadraticCell :=
  ⟨24, ![0, 10, 12, 13, 17], ![12, 252, 300, 324, 420], 13089970/10^8, 139284061/10^8⟩
theorem cell2693_ok : cell2693.linearCheck = true ∨ cell2693.check = true :=
  Or.inl (by decide +kernel)

def cell2694 : QuadraticCell :=
  ⟨24, ![0, 10, 12, 14, 14], ![12, 252, 300, 348, 348], 13089970/10^8, 172592804/10^8⟩
theorem cell2694_ok : cell2694.linearCheck = true ∨ cell2694.check = true :=
  Or.inl (by decide +kernel)

def cell2695 : QuadraticCell :=
  ⟨24, ![0, 10, 12, 14, 15], ![12, 252, 300, 348, 372], 13089970/10^8, 167257321/10^8⟩
theorem cell2695_ok : cell2695.linearCheck = true ∨ cell2695.check = true :=
  Or.inl (by decide +kernel)

def cell2696 : QuadraticCell :=
  ⟨24, ![0, 10, 12, 14, 16], ![12, 252, 300, 348, 396], 13089970/10^8, 159129451/10^8⟩
theorem cell2696_ok : cell2696.linearCheck = true ∨ cell2696.check = true :=
  Or.inl (by decide +kernel)

def cell2697 : QuadraticCell :=
  ⟨24, ![0, 10, 12, 14, 17], ![12, 252, 300, 348, 420], 13089970/10^8, 148359609/10^8⟩
theorem cell2697_ok : cell2697.linearCheck = true ∨ cell2697.check = true :=
  Or.inl (by decide +kernel)

def cell2698 : QuadraticCell :=
  ⟨24, ![0, 10, 12, 14, 18], ![12, 252, 300, 348, 444], 13089970/10^8, 135151273/10^8⟩
theorem cell2698_ok : cell2698.linearCheck = true ∨ cell2698.check = true :=
  Or.inl (by decide +kernel)

def cell2699 : QuadraticCell :=
  ⟨24, ![0, 10, 12, 14, 19], ![12, 252, 300, 348, 468], 13089970/10^8, 119763336/10^8⟩
theorem cell2699_ok : cell2699.linearCheck = true ∨ cell2699.check = true :=
  Or.inl (by decide +kernel)

def cell2700 : QuadraticCell :=
  ⟨24, ![0, 10, 12, 14, 20], ![12, 252, 300, 348, 492], 13089970/10^8, 102518599/10^8⟩
theorem cell2700_ok : cell2700.linearCheck = true ∨ cell2700.check = true :=
  Or.inl (by decide +kernel)

def cell2701 : QuadraticCell :=
  ⟨24, ![0, 10, 12, 14, 21], ![12, 252, 300, 348, 516], 13089970/10^8, 83830258/10^8⟩
theorem cell2701_ok : cell2701.linearCheck = true ∨ cell2701.check = true :=
  Or.inl (by decide +kernel)

def cell2702 : QuadraticCell :=
  ⟨24, ![0, 10, 12, 15, 15], ![12, 252, 300, 372, 372], 13089970/10^8, 165905739/10^8⟩
theorem cell2702_ok : cell2702.linearCheck = true ∨ cell2702.check = true :=
  Or.inl (by decide +kernel)

def cell2703 : QuadraticCell :=
  ⟨24, ![0, 10, 12, 15, 16], ![12, 252, 300, 372, 396], 13089970/10^8, 161828334/10^8⟩
theorem cell2703_ok : cell2703.linearCheck = true ∨ cell2703.check = true :=
  Or.inl (by decide +kernel)

def cell2704 : QuadraticCell :=
  ⟨24, ![0, 10, 12, 15, 17], ![12, 252, 300, 372, 420], 13089970/10^8, 155103724/10^8⟩
theorem cell2704_ok : cell2704.linearCheck = true ∨ cell2704.check = true :=
  Or.inl (by decide +kernel)

def cell2705 : QuadraticCell :=
  ⟨24, ![0, 10, 12, 15, 18], ![12, 252, 300, 372, 444], 13089970/10^8, 145863708/10^8⟩
theorem cell2705_ok : cell2705.linearCheck = true ∨ cell2705.check = true :=
  Or.inl (by decide +kernel)

def cell2706 : QuadraticCell :=
  ⟨24, ![0, 10, 12, 15, 19], ![12, 252, 300, 372, 468], 13089970/10^8, 134294806/10^8⟩
theorem cell2706_ok : cell2706.linearCheck = true ∨ cell2706.check = true :=
  Or.inl (by decide +kernel)

def cell2707 : QuadraticCell :=
  ⟨24, ![0, 10, 12, 15, 20], ![12, 252, 300, 372, 492], 13089970/10^8, 120642709/10^8⟩
theorem cell2707_ok : cell2707.linearCheck = true ∨ cell2707.check = true :=
  Or.inl (by decide +kernel)

def cell2708 : QuadraticCell :=
  ⟨24, ![0, 10, 12, 15, 21], ![12, 252, 300, 372, 516], 13089970/10^8, 105224104/10^8⟩
theorem cell2708_ok : cell2708.linearCheck = true ∨ cell2708.check = true :=
  Or.inl (by decide +kernel)

def cell2709 : QuadraticCell :=
  ⟨24, ![0, 10, 12, 16, 16], ![12, 252, 300, 396, 396], 13089970/10^8, 161910692/10^8⟩
theorem cell2709_ok : cell2709.linearCheck = true ∨ cell2709.check = true :=
  Or.inl (by decide +kernel)

def cell2710 : QuadraticCell :=
  ⟨24, ![0, 10, 12, 16, 17], ![12, 252, 300, 396, 420], 13089970/10^8, 159374880/10^8⟩
theorem cell2710_ok : cell2710.linearCheck = true ∨ cell2710.check = true :=
  Or.inl (by decide +kernel)

def cell2711 : QuadraticCell :=
  ⟨24, ![0, 10, 12, 16, 18], ![12, 252, 300, 396, 444], 13089970/10^8, 154271750/10^8⟩
theorem cell2711_ok : cell2711.linearCheck = true ∨ cell2711.check = true :=
  Or.inl (by decide +kernel)

def cell2712 : QuadraticCell :=
  ⟨24, ![0, 10, 12, 16, 19], ![12, 252, 300, 396, 468], 13089970/10^8, 146705179/10^8⟩
theorem cell2712_ok : cell2712.linearCheck = true ∨ cell2712.check = true :=
  Or.inl (by decide +kernel)

def cell2713 : QuadraticCell :=
  ⟨24, ![0, 10, 12, 16, 20], ![12, 252, 300, 396, 492], 13089970/10^8, 136833700/10^8⟩
theorem cell2713_ok : cell2713.linearCheck = true ∨ cell2713.check = true :=
  Or.inl (by decide +kernel)

def cell2714 : QuadraticCell :=
  ⟨24, ![0, 10, 12, 16, 21], ![12, 252, 300, 396, 516], 13089970/10^8, 124874625/10^8⟩
theorem cell2714_ok : cell2714.linearCheck = true ∨ cell2714.check = true :=
  Or.inl (by decide +kernel)

def cell2715 : QuadraticCell :=
  ⟨24, ![0, 10, 12, 17, 17], ![12, 252, 300, 420, 420], 13089970/10^8, 161085691/10^8⟩
theorem cell2715_ok : cell2715.linearCheck = true ∨ cell2715.check = true :=
  Or.inl (by decide +kernel)

def cell2716 : QuadraticCell :=
  ⟨24, ![0, 10, 12, 17, 18], ![12, 252, 300, 420, 444], 13089970/10^8, 160201577/10^8⟩
theorem cell2716_ok : cell2716.linearCheck = true ∨ cell2716.check = true :=
  Or.inl (by decide +kernel)

def cell2717 : QuadraticCell :=
  ⟨24, ![0, 10, 12, 17, 19], ![12, 252, 300, 420, 468], 13089970/10^8, 156740377/10^8⟩
theorem cell2717_ok : cell2717.linearCheck = true ∨ cell2717.check = true :=
  Or.inl (by decide +kernel)

def cell2718 : QuadraticCell :=
  ⟨24, ![0, 10, 12, 17, 20], ![12, 252, 300, 420, 492], 13089970/10^8, 150772547/10^8⟩
theorem cell2718_ok : cell2718.linearCheck = true ∨ cell2718.check = true :=
  Or.inl (by decide +kernel)

def cell2719 : QuadraticCell :=
  ⟨24, ![0, 10, 12, 17, 21], ![12, 252, 300, 420, 516], 13089970/10^8, 142422102/10^8⟩
theorem cell2719_ok : cell2719.linearCheck = true ∨ cell2719.check = true :=
  Or.inl (by decide +kernel)

def cell2720 : QuadraticCell :=
  ⟨24, ![0, 10, 12, 18, 20], ![12, 252, 300, 444, 492], 13089970/10^8, 162197910/10^8⟩
theorem cell2720_ok : cell2720.linearCheck = true ∨ cell2720.check = true :=
  Or.inl (by decide +kernel)

def cell2721 : QuadraticCell :=
  ⟨24, ![0, 10, 12, 18, 21], ![12, 252, 300, 444, 516], 13089970/10^8, 157555131/10^8⟩
theorem cell2721_ok : cell2721.linearCheck = true ∨ cell2721.check = true :=
  Or.inl (by decide +kernel)

def cell2722 : QuadraticCell :=
  ⟨24, ![0, 10, 12, 19, 20], ![12, 252, 300, 468, 492], 13089970/10^8, 170901081/10^8⟩
theorem cell2722_ok : cell2722.linearCheck = true ∨ cell2722.check = true :=
  Or.inl (by decide +kernel)

def cell2723 : QuadraticCell :=
  ⟨24, ![0, 10, 12, 19, 21], ![12, 252, 300, 468, 516], 13089970/10^8, 170008826/10^8⟩
theorem cell2723_ok : cell2723.linearCheck = true ∨ cell2723.check = true :=
  Or.inl (by decide +kernel)

def cell2724 : QuadraticCell :=
  ⟨24, ![0, 10, 12, 20, 20], ![12, 252, 300, 492, 492], 13089970/10^8, 176725354/10^8⟩
theorem cell2724_ok : cell2724.linearCheck = true ∨ cell2724.check = true :=
  Or.inl (by decide +kernel)

def cell2725 : QuadraticCell :=
  ⟨24, ![0, 10, 12, 20, 21], ![12, 252, 300, 492, 516], 13089970/10^8, 179566692/10^8⟩
theorem cell2725_ok : cell2725.linearCheck = true ∨ cell2725.check = true :=
  Or.inr (by decide +kernel)

def cell2726 : QuadraticCell :=
  ⟨24, ![0, 10, 12, 20, 22], ![12, 252, 300, 492, 540], 13089970/10^8, 179374549/10^8⟩
theorem cell2726_ok : cell2726.linearCheck = true ∨ cell2726.check = true :=
  Or.inl (by decide +kernel)

def cell2727 : QuadraticCell :=
  ⟨24, ![0, 10, 12, 21, 21], ![12, 252, 300, 516, 516], 13089970/10^8, 186063189/10^8⟩
theorem cell2727_ok : cell2727.linearCheck = true ∨ cell2727.check = true :=
  Or.inr (by decide +kernel)

def cell2728 : QuadraticCell :=
  ⟨24, ![0, 10, 12, 21, 22], ![12, 252, 300, 516, 540], 13089970/10^8, 189386026/10^8⟩
theorem cell2728_ok : cell2728.linearCheck = true ∨ cell2728.check = true :=
  Or.inr (by decide +kernel)

def cell2729 : QuadraticCell :=
  ⟨24, ![0, 10, 12, 22, 22], ![12, 252, 300, 540, 540], 13089970/10^8, 196157056/10^8⟩
theorem cell2729_ok : cell2729.linearCheck = true ∨ cell2729.check = true :=
  Or.inr (by decide +kernel)

def cell2730 : QuadraticCell :=
  ⟨24, ![0, 10, 13, 13, 13], ![12, 252, 324, 324, 324], 13089970/10^8, 181848519/10^8⟩
theorem cell2730_ok : cell2730.linearCheck = true ∨ cell2730.check = true :=
  Or.inr (by decide +kernel)

def cell2731 : QuadraticCell :=
  ⟨24, ![0, 10, 13, 13, 14], ![12, 252, 324, 324, 348], 13089970/10^8, 179366423/10^8⟩
theorem cell2731_ok : cell2731.linearCheck = true ∨ cell2731.check = true :=
  Or.inl (by decide +kernel)

def cell2732 : QuadraticCell :=
  ⟨24, ![0, 10, 13, 13, 15], ![12, 252, 324, 324, 372], 13089970/10^8, 173847313/10^8⟩
theorem cell2732_ok : cell2732.linearCheck = true ∨ cell2732.check = true :=
  Or.inl (by decide +kernel)

def cell2733 : QuadraticCell :=
  ⟨24, ![0, 10, 13, 13, 16], ![12, 252, 324, 324, 396], 13089970/10^8, 165388808/10^8⟩
theorem cell2733_ok : cell2733.linearCheck = true ∨ cell2733.check = true :=
  Or.inl (by decide +kernel)

def cell2734 : QuadraticCell :=
  ⟨24, ![0, 10, 13, 13, 17], ![12, 252, 324, 324, 420], 13089970/10^8, 154141395/10^8⟩
theorem cell2734_ok : cell2734.linearCheck = true ∨ cell2734.check = true :=
  Or.inl (by decide +kernel)

def cell2735 : QuadraticCell :=
  ⟨24, ![0, 10, 13, 14, 14], ![12, 252, 324, 348, 348], 13089970/10^8, 180661868/10^8⟩
theorem cell2735_ok : cell2735.linearCheck = true ∨ cell2735.check = true :=
  Or.inr (by decide +kernel)

def cell2736 : QuadraticCell :=
  ⟨24, ![0, 10, 13, 14, 15], ![12, 252, 324, 348, 372], 13089970/10^8, 178901677/10^8⟩
theorem cell2736_ok : cell2736.linearCheck = true ∨ cell2736.check = true :=
  Or.inl (by decide +kernel)

def cell2737 : QuadraticCell :=
  ⟨24, ![0, 10, 13, 14, 16], ![12, 252, 324, 348, 396], 13089970/10^8, 174117040/10^8⟩
theorem cell2737_ok : cell2737.linearCheck = true ∨ cell2737.check = true :=
  Or.inl (by decide +kernel)

def cell2738 : QuadraticCell :=
  ⟨24, ![0, 10, 13, 14, 17], ![12, 252, 324, 348, 420], 13089970/10^8, 166392965/10^8⟩
theorem cell2738_ok : cell2738.linearCheck = true ∨ cell2738.check = true :=
  Or.inl (by decide +kernel)

def cell2739 : QuadraticCell :=
  ⟨24, ![0, 10, 13, 14, 18], ![12, 252, 324, 348, 444], 13089970/10^8, 155867487/10^8⟩
theorem cell2739_ok : cell2739.linearCheck = true ∨ cell2739.check = true :=
  Or.inl (by decide +kernel)

def cell2740 : QuadraticCell :=
  ⟨24, ![0, 10, 13, 14, 19], ![12, 252, 324, 348, 468], 13089970/10^8, 142730738/10^8⟩
theorem cell2740_ok : cell2740.linearCheck = true ∨ cell2740.check = true :=
  Or.inl (by decide +kernel)

def cell2741 : QuadraticCell :=
  ⟨24, ![0, 10, 13, 14, 20], ![12, 252, 324, 348, 492], 13089970/10^8, 127224638/10^8⟩
theorem cell2741_ok : cell2741.linearCheck = true ∨ cell2741.check = true :=
  Or.inl (by decide +kernel)

def cell2742 : QuadraticCell :=
  ⟨24, ![0, 10, 13, 14, 21], ![12, 252, 324, 348, 516], 13089970/10^8, 109645218/10^8⟩
theorem cell2742_ok : cell2742.linearCheck = true ∨ cell2742.check = true :=
  Or.inl (by decide +kernel)

def cell2743 : QuadraticCell :=
  ⟨24, ![0, 10, 13, 15, 15], ![12, 252, 324, 372, 372], 13089970/10^8, 180930585/10^8⟩
theorem cell2743_ok : cell2743.linearCheck = true ∨ cell2743.check = true :=
  Or.inr (by decide +kernel)

def cell2744 : QuadraticCell :=
  ⟨24, ![0, 10, 13, 15, 16], ![12, 252, 324, 372, 396], 13089970/10^8, 179898125/10^8⟩
theorem cell2744_ok : cell2744.linearCheck = true ∨ cell2744.check = true :=
  Or.inr (by decide +kernel)

def cell2745 : QuadraticCell :=
  ⟨24, ![0, 10, 13, 15, 17], ![12, 252, 324, 372, 420], 13089970/10^8, 175822565/10^8⟩
theorem cell2745_ok : cell2745.linearCheck = true ∨ cell2745.check = true :=
  Or.inl (by decide +kernel)

def cell2746 : QuadraticCell :=
  ⟨24, ![0, 10, 13, 15, 18], ![12, 252, 324, 372, 444], 13089970/10^8, 168776160/10^8⟩
theorem cell2746_ok : cell2746.linearCheck = true ∨ cell2746.check = true :=
  Or.inl (by decide +kernel)

def cell2747 : QuadraticCell :=
  ⟨24, ![0, 10, 13, 15, 19], ![12, 252, 324, 372, 468], 13089970/10^8, 158884442/10^8⟩
theorem cell2747_ok : cell2747.linearCheck = true ∨ cell2747.check = true :=
  Or.inl (by decide +kernel)

def cell2748 : QuadraticCell :=
  ⟨24, ![0, 10, 13, 15, 20], ![12, 252, 324, 372, 492], 13089970/10^8, 146325228/10^8⟩
theorem cell2748_ok : cell2748.linearCheck = true ∨ cell2748.check = true :=
  Or.inl (by decide +kernel)

def cell2749 : QuadraticCell :=
  ⟨24, ![0, 10, 13, 15, 21], ![12, 252, 324, 372, 516], 13089970/10^8, 131327978/10^8⟩
theorem cell2749_ok : cell2749.linearCheck = true ∨ cell2749.check = true :=
  Or.inl (by decide +kernel)

def cell2750 : QuadraticCell :=
  ⟨24, ![0, 10, 13, 16, 16], ![12, 252, 324, 396, 396], 13089970/10^8, 182630120/10^8⟩
theorem cell2750_ok : cell2750.linearCheck = true ∨ cell2750.check = true :=
  Or.inr (by decide +kernel)

def cell2751 : QuadraticCell :=
  ⟨24, ![0, 10, 13, 16, 17], ![12, 252, 324, 396, 420], 13089970/10^8, 182264985/10^8⟩
theorem cell2751_ok : cell2751.linearCheck = true ∨ cell2751.check = true :=
  Or.inr (by decide +kernel)

def cell2752 : QuadraticCell :=
  ⟨24, ![0, 10, 13, 16, 18], ![12, 252, 324, 396, 444], 13089970/10^8, 178809135/10^8⟩
theorem cell2752_ok : cell2752.linearCheck = true ∨ cell2752.check = true :=
  Or.inl (by decide +kernel)

def cell2753 : QuadraticCell :=
  ⟨24, ![0, 10, 13, 16, 19], ![12, 252, 324, 396, 468], 13089970/10^8, 172323369/10^8⟩
theorem cell2753_ok : cell2753.linearCheck = true ∨ cell2753.check = true :=
  Or.inl (by decide +kernel)

def cell2754 : QuadraticCell :=
  ⟨24, ![0, 10, 13, 16, 20], ![12, 252, 324, 396, 492], 13089970/10^8, 162922171/10^8⟩
theorem cell2754_ok : cell2754.linearCheck = true ∨ cell2754.check = true :=
  Or.inl (by decide +kernel)

def cell2755 : QuadraticCell :=
  ⟨24, ![0, 10, 13, 16, 21], ![12, 252, 324, 396, 516], 13089970/10^8, 150772547/10^8⟩
theorem cell2755_ok : cell2755.linearCheck = true ∨ cell2755.check = true :=
  Or.inl (by decide +kernel)

def cell2756 : QuadraticCell :=
  ⟨24, ![0, 10, 13, 17, 17], ![12, 252, 324, 420, 420], 13089970/10^8, 185607801/10^8⟩
theorem cell2756_ok : cell2756.linearCheck = true ∨ cell2756.check = true :=
  Or.inr (by decide +kernel)

def cell2757 : QuadraticCell :=
  ⟨24, ![0, 10, 13, 17, 18], ![12, 252, 324, 420, 444], 13089970/10^8, 185792795/10^8⟩
theorem cell2757_ok : cell2757.linearCheck = true ∨ cell2757.check = true :=
  Or.inr (by decide +kernel)

def cell2758 : QuadraticCell :=
  ⟨24, ![0, 10, 13, 17, 19], ![12, 252, 324, 420, 468], 13089970/10^8, 182816748/10^8⟩
theorem cell2758_ok : cell2758.linearCheck = true ∨ cell2758.check = true :=
  Or.inr (by decide +kernel)

def cell2759 : QuadraticCell :=
  ⟨24, ![0, 10, 13, 17, 20], ![12, 252, 324, 420, 492], 13089970/10^8, 176731482/10^8⟩
theorem cell2759_ok : cell2759.linearCheck = true ∨ cell2759.check = true :=
  Or.inl (by decide +kernel)

def cell2760 : QuadraticCell :=
  ⟨24, ![0, 10, 13, 17, 21], ![12, 252, 324, 420, 516], 13089970/10^8, 167643155/10^8⟩
theorem cell2760_ok : cell2760.linearCheck = true ∨ cell2760.check = true :=
  Or.inl (by decide +kernel)

def cell2761 : QuadraticCell :=
  ⟨24, ![0, 10, 13, 18, 20], ![12, 252, 324, 444, 492], 13089970/10^8, 187516878/10^8⟩
theorem cell2761_ok : cell2761.linearCheck = true ∨ cell2761.check = true :=
  Or.inr (by decide +kernel)

def cell2762 : QuadraticCell :=
  ⟨24, ![0, 10, 13, 18, 21], ![12, 252, 324, 444, 516], 13089970/10^8, 181649535/10^8⟩
theorem cell2762_ok : cell2762.linearCheck = true ∨ cell2762.check = true :=
  Or.inr (by decide +kernel)

def cell2763 : QuadraticCell :=
  ⟨24, ![0, 10, 13, 19, 20], ![12, 252, 324, 468, 492], 13089970/10^8, 195093816/10^8⟩
theorem cell2763_ok : cell2763.linearCheck = true ∨ cell2763.check = true :=
  Or.inr (by decide +kernel)

def cell2764 : QuadraticCell :=
  ⟨24, ![0, 10, 13, 19, 21], ![12, 252, 324, 468, 516], 13089970/10^8, 192551123/10^8⟩
theorem cell2764_ok : cell2764.linearCheck = true ∨ cell2764.check = true :=
  Or.inr (by decide +kernel)

def cell2765 : QuadraticCell :=
  ⟨24, ![0, 10, 13, 20, 20], ![12, 252, 324, 492, 492], 13089970/10^8, 199332653/10^8⟩
theorem cell2765_ok : cell2765.linearCheck = true ∨ cell2765.check = true :=
  Or.inr (by decide +kernel)

def cell2766 : QuadraticCell :=
  ⟨24, ![0, 10, 13, 20, 21], ![12, 252, 324, 492, 516], 13089970/10^8, 200160859/10^8⟩
theorem cell2766_ok : cell2766.linearCheck = true ∨ cell2766.check = true :=
  Or.inr (by decide +kernel)

def cell2767 : QuadraticCell :=
  ⟨24, ![0, 10, 13, 20, 22], ![12, 252, 324, 492, 540], 13089970/10^8, 197564263/10^8⟩
theorem cell2767_ok : cell2767.linearCheck = true ∨ cell2767.check = true :=
  Or.inr (by decide +kernel)

def cell2768 : QuadraticCell :=
  ⟨24, ![0, 10, 13, 21, 21], ![12, 252, 324, 516, 516], 13089970/10^8, 204348230/10^8⟩
theorem cell2768_ok : cell2768.linearCheck = true ∨ cell2768.check = true :=
  Or.inr (by decide +kernel)

def cell2769 : QuadraticCell :=
  ⟨24, ![0, 10, 13, 21, 22], ![12, 252, 324, 516, 540], 13089970/10^8, 205041441/10^8⟩
theorem cell2769_ok : cell2769.linearCheck = true ∨ cell2769.check = true :=
  Or.inr (by decide +kernel)

def cell2770 : QuadraticCell :=
  ⟨24, ![0, 10, 13, 22, 22], ![12, 252, 324, 540, 540], 13089970/10^8, 209018548/10^8⟩
theorem cell2770_ok : cell2770.linearCheck = true ∨ cell2770.check = true :=
  Or.inr (by decide +kernel)

def cell2771 : QuadraticCell :=
  ⟨24, ![0, 10, 14, 14, 14], ![12, 252, 348, 348, 348], 13089970/10^8, 185655795/10^8⟩
theorem cell2771_ok : cell2771.linearCheck = true ∨ cell2771.check = true :=
  Or.inr (by decide +kernel)

def cell2772 : QuadraticCell :=
  ⟨24, ![0, 10, 14, 14, 15], ![12, 252, 348, 348, 372], 13089970/10^8, 187487863/10^8⟩
theorem cell2772_ok : cell2772.linearCheck = true ∨ cell2772.check = true :=
  Or.inr (by decide +kernel)

def cell2773 : QuadraticCell :=
  ⟨24, ![0, 10, 14, 14, 16], ![12, 252, 348, 348, 396], 13089970/10^8, 186126292/10^8⟩
theorem cell2773_ok : cell2773.linearCheck = true ∨ cell2773.check = true :=
  Or.inr (by decide +kernel)

def cell2774 : QuadraticCell :=
  ⟨24, ![0, 10, 14, 14, 17], ![12, 252, 348, 348, 420], 13089970/10^8, 181594699/10^8⟩
theorem cell2774_ok : cell2774.linearCheck = true ∨ cell2774.check = true :=
  Or.inr (by decide +kernel)

def cell2775 : QuadraticCell :=
  ⟨24, ![0, 10, 14, 14, 18], ![12, 252, 348, 348, 444], 13089970/10^8, 173971759/10^8⟩
theorem cell2775_ok : cell2775.linearCheck = true ∨ cell2775.check = true :=
  Or.inl (by decide +kernel)

def cell2776 : QuadraticCell :=
  ⟨24, ![0, 10, 14, 14, 19], ![12, 252, 348, 348, 468], 13089970/10^8, 163390100/10^8⟩
theorem cell2776_ok : cell2776.linearCheck = true ∨ cell2776.check = true :=
  Or.inl (by decide +kernel)

def cell2777 : QuadraticCell :=
  ⟨24, ![0, 10, 14, 14, 20], ![12, 252, 348, 348, 492], 13089970/10^8, 150034561/10^8⟩
theorem cell2777_ok : cell2777.linearCheck = true ∨ cell2777.check = true :=
  Or.inl (by decide +kernel)

def cell2778 : QuadraticCell :=
  ⟨24, ![0, 10, 14, 14, 21], ![12, 252, 348, 348, 516], 13089970/10^8, 134140125/10^8⟩
theorem cell2778_ok : cell2778.linearCheck = true ∨ cell2778.check = true :=
  Or.inl (by decide +kernel)

def cell2779 : QuadraticCell :=
  ⟨24, ![0, 10, 14, 15, 15], ![12, 252, 348, 372, 372], 13089970/10^8, 192868583/10^8⟩
theorem cell2779_ok : cell2779.linearCheck = true ∨ cell2779.check = true :=
  Or.inr (by decide +kernel)

def cell2780 : QuadraticCell :=
  ⟨24, ![0, 10, 14, 15, 16], ![12, 252, 348, 372, 396], 13089970/10^8, 194951566/10^8⟩
theorem cell2780_ok : cell2780.linearCheck = true ∨ cell2780.check = true :=
  Or.inr (by decide +kernel)

def cell2781 : QuadraticCell :=
  ⟨24, ![0, 10, 14, 15, 17], ![12, 252, 348, 372, 420], 13089970/10^8, 193701098/10^8⟩
theorem cell2781_ok : cell2781.linearCheck = true ∨ cell2781.check = true :=
  Or.inr (by decide +kernel)

def cell2782 : QuadraticCell :=
  ⟨24, ![0, 10, 14, 15, 18], ![12, 252, 348, 372, 444], 13089970/10^8, 189138618/10^8⟩
theorem cell2782_ok : cell2782.linearCheck = true ∨ cell2782.check = true :=
  Or.inr (by decide +kernel)

def cell2783 : QuadraticCell :=
  ⟨24, ![0, 10, 14, 15, 19], ![12, 252, 348, 372, 468], 13089970/10^8, 181342361/10^8⟩
theorem cell2783_ok : cell2783.linearCheck = true ∨ cell2783.check = true :=
  Or.inr (by decide +kernel)

def cell2784 : QuadraticCell :=
  ⟨24, ![0, 10, 14, 15, 20], ![12, 252, 348, 372, 492], 13089970/10^8, 170446058/10^8⟩
theorem cell2784_ok : cell2784.linearCheck = true ∨ cell2784.check = true :=
  Or.inl (by decide +kernel)

def cell2785 : QuadraticCell :=
  ⟨24, ![0, 10, 14, 15, 21], ![12, 252, 348, 372, 516], 13089970/10^8, 156636720/10^8⟩
theorem cell2785_ok : cell2785.linearCheck = true ∨ cell2785.check = true :=
  Or.inl (by decide +kernel)

def cell2786 : QuadraticCell :=
  ⟨24, ![0, 10, 14, 16, 20], ![12, 252, 348, 396, 492], 13089970/10^8, 188055268/10^8⟩
theorem cell2786_ok : cell2786.linearCheck = true ∨ cell2786.check = true :=
  Or.inr (by decide +kernel)

def cell2787 : QuadraticCell :=
  ⟨24, ![0, 10, 14, 16, 21], ![12, 252, 348, 396, 516], 13089970/10^8, 176637338/10^8⟩
theorem cell2787_ok : cell2787.linearCheck = true ∨ cell2787.check = true :=
  Or.inl (by decide +kernel)

def cell2788 : QuadraticCell :=
  ⟨24, ![0, 10, 15, 15, 21], ![12, 252, 372, 372, 516], 13089970/10^8, 180109739/10^8⟩
theorem cell2788_ok : cell2788.linearCheck = true ∨ cell2788.check = true :=
  Or.inr (by decide +kernel)

def cell2789 : QuadraticCell :=
  ⟨24, ![0, 10, 17, 19, 20], ![12, 252, 420, 468, 492], 13089970/10^8, 292217912/10^8⟩
theorem cell2789_ok : cell2789.linearCheck = true ∨ cell2789.check = true :=
  Or.inr (by decide +kernel)

def cell2790 : QuadraticCell :=
  ⟨24, ![0, 11, 11, 11, 12], ![12, 276, 276, 276, 300], 13089970/10^8, 201279180/10^8⟩
theorem cell2790_ok : cell2790.linearCheck = true ∨ cell2790.check = true :=
  Or.inr (by decide +kernel)

def cell2791 : QuadraticCell :=
  ⟨24, ![0, 11, 11, 11, 13], ![12, 276, 276, 276, 324], 13089970/10^8, 191185964/10^8⟩
theorem cell2791_ok : cell2791.linearCheck = true ∨ cell2791.check = true :=
  Or.inr (by decide +kernel)

def cell2792 : QuadraticCell :=
  ⟨24, ![0, 11, 11, 11, 14], ![12, 276, 276, 276, 348], 13089970/10^8, 177835565/10^8⟩
theorem cell2792_ok : cell2792.linearCheck = true ∨ cell2792.check = true :=
  Or.inl (by decide +kernel)

def cell2793 : QuadraticCell :=
  ⟨24, ![0, 11, 11, 11, 15], ![12, 276, 276, 276, 372], 13089970/10^8, 161459877/10^8⟩
theorem cell2793_ok : cell2793.linearCheck = true ∨ cell2793.check = true :=
  Or.inl (by decide +kernel)

def cell2794 : QuadraticCell :=
  ⟨24, ![0, 11, 11, 12, 12], ![12, 276, 276, 300, 300], 13089970/10^8, 197864452/10^8⟩
theorem cell2794_ok : cell2794.linearCheck = true ∨ cell2794.check = true :=
  Or.inr (by decide +kernel)

def cell2795 : QuadraticCell :=
  ⟨24, ![0, 11, 11, 12, 13], ![12, 276, 276, 300, 324], 13089970/10^8, 191064468/10^8⟩
theorem cell2795_ok : cell2795.linearCheck = true ∨ cell2795.check = true :=
  Or.inr (by decide +kernel)

def cell2796 : QuadraticCell :=
  ⟨24, ![0, 11, 11, 12, 14], ![12, 276, 276, 300, 348], 13089970/10^8, 180995608/10^8⟩
theorem cell2796_ok : cell2796.linearCheck = true ∨ cell2796.check = true :=
  Or.inr (by decide +kernel)

def cell2797 : QuadraticCell :=
  ⟨24, ![0, 11, 11, 12, 15], ![12, 276, 276, 300, 372], 13089970/10^8, 167830203/10^8⟩
theorem cell2797_ok : cell2797.linearCheck = true ∨ cell2797.check = true :=
  Or.inl (by decide +kernel)

def cell2798 : QuadraticCell :=
  ⟨24, ![0, 11, 11, 13, 13], ![12, 276, 276, 324, 324], 13089970/10^8, 187680280/10^8⟩
theorem cell2798_ok : cell2798.linearCheck = true ∨ cell2798.check = true :=
  Or.inr (by decide +kernel)

def cell2799 : QuadraticCell :=
  ⟨24, ![0, 11, 11, 13, 14], ![12, 276, 276, 324, 348], 13089970/10^8, 181091667/10^8⟩
theorem cell2799_ok : cell2799.linearCheck = true ∨ cell2799.check = true :=
  Or.inr (by decide +kernel)

def cell2800 : QuadraticCell :=
  ⟨24, ![0, 11, 11, 13, 15], ![12, 276, 276, 324, 372], 13089970/10^8, 171412143/10^8⟩
theorem cell2800_ok : cell2800.linearCheck = true ∨ cell2800.check = true :=
  Or.inl (by decide +kernel)

def cell2801 : QuadraticCell :=
  ⟨24, ![0, 11, 11, 14, 14], ![12, 276, 276, 348, 348], 13089970/10^8, 178122044/10^8⟩
theorem cell2801_ok : cell2801.linearCheck = true ∨ cell2801.check = true :=
  Or.inl (by decide +kernel)

def cell2802 : QuadraticCell :=
  ⟨24, ![0, 11, 11, 14, 15], ![12, 276, 276, 348, 372], 13089970/10^8, 172139242/10^8⟩
theorem cell2802_ok : cell2802.linearCheck = true ∨ cell2802.check = true :=
  Or.inl (by decide +kernel)

def cell2803 : QuadraticCell :=
  ⟨24, ![0, 11, 11, 15, 15], ![12, 276, 276, 372, 372], 13089970/10^8, 169998064/10^8⟩
theorem cell2803_ok : cell2803.linearCheck = true ∨ cell2803.check = true :=
  Or.inl (by decide +kernel)

def cell2804 : QuadraticCell :=
  ⟨24, ![0, 11, 11, 20, 20], ![12, 276, 276, 492, 492], 13089970/10^8, 171219113/10^8⟩
theorem cell2804_ok : cell2804.linearCheck = true ∨ cell2804.check = true :=
  Or.inl (by decide +kernel)

def cell2805 : QuadraticCell :=
  ⟨24, ![0, 11, 11, 20, 21], ![12, 276, 276, 492, 516], 13089970/10^8, 173527318/10^8⟩
theorem cell2805_ok : cell2805.linearCheck = true ∨ cell2805.check = true :=
  Or.inl (by decide +kernel)

def cell2806 : QuadraticCell :=
  ⟨24, ![0, 11, 11, 20, 22], ![12, 276, 276, 492, 540], 13089970/10^8, 172935251/10^8⟩
theorem cell2806_ok : cell2806.linearCheck = true ∨ cell2806.check = true :=
  Or.inl (by decide +kernel)

def cell2807 : QuadraticCell :=
  ⟨24, ![0, 11, 11, 21, 21], ![12, 276, 276, 516, 516], 13089970/10^8, 179639758/10^8⟩
theorem cell2807_ok : cell2807.linearCheck = true ∨ cell2807.check = true :=
  Or.inr (by decide +kernel)

def cell2808 : QuadraticCell :=
  ⟨24, ![0, 11, 11, 21, 22], ![12, 276, 276, 516, 540], 13089970/10^8, 182706974/10^8⟩
theorem cell2808_ok : cell2808.linearCheck = true ∨ cell2808.check = true :=
  Or.inr (by decide +kernel)

def cell2809 : QuadraticCell :=
  ⟨24, ![0, 11, 11, 22, 22], ![12, 276, 276, 540, 540], 13089970/10^8, 189357337/10^8⟩
theorem cell2809_ok : cell2809.linearCheck = true ∨ cell2809.check = true :=
  Or.inr (by decide +kernel)

def cell2810 : QuadraticCell :=
  ⟨24, ![0, 11, 12, 12, 12], ![12, 276, 300, 300, 300], 13089970/10^8, 197864452/10^8⟩
theorem cell2810_ok : cell2810.linearCheck = true ∨ cell2810.check = true :=
  Or.inr (by decide +kernel)

def cell2811 : QuadraticCell :=
  ⟨24, ![0, 11, 12, 12, 13], ![12, 276, 300, 300, 324], 13089970/10^8, 194479192/10^8⟩
theorem cell2811_ok : cell2811.linearCheck = true ∨ cell2811.check = true :=
  Or.inr (by decide +kernel)

def cell2812 : QuadraticCell :=
  ⟨24, ![0, 11, 12, 12, 14], ![12, 276, 300, 300, 348], 13089970/10^8, 187766608/10^8⟩
theorem cell2812_ok : cell2812.linearCheck = true ∨ cell2812.check = true :=
  Or.inr (by decide +kernel)

def cell2813 : QuadraticCell :=
  ⟨24, ![0, 11, 12, 12, 15], ![12, 276, 300, 300, 372], 13089970/10^8, 177841585/10^8⟩
theorem cell2813_ok : cell2813.linearCheck = true ∨ cell2813.check = true :=
  Or.inl (by decide +kernel)

def cell2814 : QuadraticCell :=
  ⟨24, ![0, 11, 12, 12, 16], ![12, 276, 300, 300, 396], 13089970/10^8, 164873995/10^8⟩
theorem cell2814_ok : cell2814.linearCheck = true ∨ cell2814.check = true :=
  Or.inl (by decide +kernel)

def cell2815 : QuadraticCell :=
  ⟨24, ![0, 11, 12, 12, 17], ![12, 276, 300, 300, 420], 13089970/10^8, 149085811/10^8⟩
theorem cell2815_ok : cell2815.linearCheck = true ∨ cell2815.check = true :=
  Or.inl (by decide +kernel)

def cell2816 : QuadraticCell :=
  ⟨24, ![0, 11, 12, 13, 13], ![12, 276, 300, 324, 324], 13089970/10^8, 194568593/10^8⟩
theorem cell2816_ok : cell2816.linearCheck = true ∨ cell2816.check = true :=
  Or.inr (by decide +kernel)

def cell2817 : QuadraticCell :=
  ⟨24, ![0, 11, 12, 13, 14], ![12, 276, 300, 324, 348], 13089970/10^8, 191331141/10^8⟩
theorem cell2817_ok : cell2817.linearCheck = true ∨ cell2817.check = true :=
  Or.inr (by decide +kernel)

def cell2818 : QuadraticCell :=
  ⟨24, ![0, 11, 12, 13, 15], ![12, 276, 300, 324, 372], 13089970/10^8, 184822347/10^8⟩
theorem cell2818_ok : cell2818.linearCheck = true ∨ cell2818.check = true :=
  Or.inr (by decide +kernel)

def cell2819 : QuadraticCell :=
  ⟨24, ![0, 11, 12, 13, 16], ![12, 276, 300, 324, 396], 13089970/10^8, 175153841/10^8⟩
theorem cell2819_ok : cell2819.linearCheck = true ∨ cell2819.check = true :=
  Or.inl (by decide +kernel)

def cell2820 : QuadraticCell :=
  ⟨24, ![0, 11, 12, 13, 17], ![12, 276, 300, 324, 420], 13089970/10^8, 162491527/10^8⟩
theorem cell2820_ok : cell2820.linearCheck = true ∨ cell2820.check = true :=
  Or.inl (by decide +kernel)

def cell2821 : QuadraticCell :=
  ⟨24, ![0, 11, 12, 14, 14], ![12, 276, 300, 348, 348], 13089970/10^8, 191627870/10^8⟩
theorem cell2821_ok : cell2821.linearCheck = true ∨ cell2821.check = true :=
  Or.inr (by decide +kernel)

def cell2822 : QuadraticCell :=
  ⟨24, ![0, 11, 12, 14, 15], ![12, 276, 300, 348, 372], 13089970/10^8, 188651689/10^8⟩
theorem cell2822_ok : cell2822.linearCheck = true ∨ cell2822.check = true :=
  Or.inr (by decide +kernel)

def cell2823 : QuadraticCell :=
  ⟨24, ![0, 11, 12, 14, 16], ![12, 276, 300, 348, 396], 13089970/10^8, 182453808/10^8⟩
theorem cell2823_ok : cell2823.linearCheck = true ∨ cell2823.check = true :=
  Or.inr (by decide +kernel)

def cell2824 : QuadraticCell :=
  ⟨24, ![0, 11, 12, 14, 17], ![12, 276, 300, 348, 420], 13089970/10^8, 173140935/10^8⟩
theorem cell2824_ok : cell2824.linearCheck = true ∨ cell2824.check = true :=
  Or.inl (by decide +kernel)

def cell2825 : QuadraticCell :=
  ⟨24, ![0, 11, 12, 14, 18], ![12, 276, 300, 348, 444], 13089970/10^8, 160873599/10^8⟩
theorem cell2825_ok : cell2825.linearCheck = true ∨ cell2825.check = true :=
  Or.inl (by decide +kernel)

def cell2826 : QuadraticCell :=
  ⟨24, ![0, 11, 12, 14, 19], ![12, 276, 300, 348, 468], 13089970/10^8, 145863708/10^8⟩
theorem cell2826_ok : cell2826.linearCheck = true ∨ cell2826.check = true :=
  Or.inl (by decide +kernel)

def cell2827 : QuadraticCell :=
  ⟨24, ![0, 11, 12, 14, 20], ![12, 276, 300, 348, 492], 13089970/10^8, 128371589/10^8⟩
theorem cell2827_ok : cell2827.linearCheck = true ∨ cell2827.check = true :=
  Or.inl (by decide +kernel)

def cell2828 : QuadraticCell :=
  ⟨24, ![0, 11, 12, 14, 21], ![12, 276, 300, 348, 516], 13089970/10^8, 108703034/10^8⟩
theorem cell2828_ok : cell2828.linearCheck = true ∨ cell2828.check = true :=
  Or.inl (by decide +kernel)

def cell2829 : QuadraticCell :=
  ⟨24, ![0, 11, 12, 15, 15], ![12, 276, 300, 372, 372], 13089970/10^8, 189263430/10^8⟩
theorem cell2829_ok : cell2829.linearCheck = true ∨ cell2829.check = true :=
  Or.inr (by decide +kernel)

def cell2830 : QuadraticCell :=
  ⟨24, ![0, 11, 12, 15, 16], ![12, 276, 300, 372, 396], 13089970/10^8, 186647001/10^8⟩
theorem cell2830_ok : cell2830.linearCheck = true ∨ cell2830.check = true :=
  Or.inr (by decide +kernel)

def cell2831 : QuadraticCell :=
  ⟨24, ![0, 11, 12, 15, 17], ![12, 276, 300, 372, 420], 13089970/10^8, 180847611/10^8⟩
theorem cell2831_ok : cell2831.linearCheck = true ∨ cell2831.check = true :=
  Or.inr (by decide +kernel)

def cell2832 : QuadraticCell :=
  ⟨24, ![0, 11, 12, 15, 18], ![12, 276, 300, 372, 444], 13089970/10^8, 171965557/10^8⟩
theorem cell2832_ok : cell2832.linearCheck = true ∨ cell2832.check = true :=
  Or.inl (by decide +kernel)

def cell2833 : QuadraticCell :=
  ⟨24, ![0, 11, 12, 15, 19], ![12, 276, 300, 372, 468], 13089970/10^8, 160154747/10^8⟩
theorem cell2833_ok : cell2833.linearCheck = true ∨ cell2833.check = true :=
  Or.inl (by decide +kernel)

def cell2834 : QuadraticCell :=
  ⟨24, ![0, 11, 12, 15, 20], ![12, 276, 300, 372, 492], 13089970/10^8, 145620563/10^8⟩
theorem cell2834_ok : cell2834.linearCheck = true ∨ cell2834.check = true :=
  Or.inl (by decide +kernel)

def cell2835 : QuadraticCell :=
  ⟨24, ![0, 11, 12, 15, 21], ![12, 276, 300, 372, 516], 13089970/10^8, 128617390/10^8⟩
theorem cell2835_ok : cell2835.linearCheck = true ∨ cell2835.check = true :=
  Or.inl (by decide +kernel)

def cell2836 : QuadraticCell :=
  ⟨24, ![0, 11, 12, 16, 16], ![12, 276, 300, 396, 396], 13089970/10^8, 187660671/10^8⟩
theorem cell2836_ok : cell2836.linearCheck = true ∨ cell2836.check = true :=
  Or.inr (by decide +kernel)

def cell2837 : QuadraticCell :=
  ⟨24, ![0, 11, 12, 16, 17], ![12, 276, 300, 396, 420], 13089970/10^8, 185477243/10^8⟩
theorem cell2837_ok : cell2837.linearCheck = true ∨ cell2837.check = true :=
  Or.inr (by decide +kernel)

def cell2838 : QuadraticCell :=
  ⟨24, ![0, 11, 12, 16, 18], ![12, 276, 300, 396, 444], 13089970/10^8, 180134578/10^8⟩
theorem cell2838_ok : cell2838.linearCheck = true ∨ cell2838.check = true :=
  Or.inr (by decide +kernel)

def cell2839 : QuadraticCell :=
  ⟨24, ![0, 11, 12, 16, 19], ![12, 276, 300, 396, 468], 13089970/10^8, 171725419/10^8⟩
theorem cell2839_ok : cell2839.linearCheck = true ∨ cell2839.check = true :=
  Or.inl (by decide +kernel)

def cell2840 : QuadraticCell :=
  ⟨24, ![0, 11, 12, 16, 20], ![12, 276, 300, 396, 492], 13089970/10^8, 160396098/10^8⟩
theorem cell2840_ok : cell2840.linearCheck = true ∨ cell2840.check = true :=
  Or.inl (by decide +kernel)

def cell2841 : QuadraticCell :=
  ⟨24, ![0, 11, 12, 16, 21], ![12, 276, 300, 396, 516], 13089970/10^8, 146344644/10^8⟩
theorem cell2841_ok : cell2841.linearCheck = true ∨ cell2841.check = true :=
  Or.inl (by decide +kernel)

def cell2842 : QuadraticCell :=
  ⟨24, ![0, 11, 12, 17, 17], ![12, 276, 300, 420, 420], 13089970/10^8, 186949339/10^8⟩
theorem cell2842_ok : cell2842.linearCheck = true ∨ cell2842.check = true :=
  Or.inr (by decide +kernel)

def cell2843 : QuadraticCell :=
  ⟨24, ![0, 11, 12, 17, 18], ![12, 276, 300, 420, 444], 13089970/10^8, 185238329/10^8⟩
theorem cell2843_ok : cell2843.linearCheck = true ∨ cell2843.check = true :=
  Or.inr (by decide +kernel)

def cell2844 : QuadraticCell :=
  ⟨24, ![0, 11, 12, 17, 19], ![12, 276, 300, 420, 468], 13089970/10^8, 180373933/10^8⟩
theorem cell2844_ok : cell2844.linearCheck = true ∨ cell2844.check = true :=
  Or.inr (by decide +kernel)

def cell2845 : QuadraticCell :=
  ⟨24, ![0, 11, 12, 17, 20], ![12, 276, 300, 420, 492], 13089970/10^8, 172440737/10^8⟩
theorem cell2845_ok : cell2845.linearCheck = true ∨ cell2845.check = true :=
  Or.inl (by decide +kernel)

def cell2846 : QuadraticCell :=
  ⟨24, ![0, 11, 12, 17, 21], ![12, 276, 300, 420, 516], 13089970/10^8, 161577034/10^8⟩
theorem cell2846_ok : cell2846.linearCheck = true ∨ cell2846.check = true :=
  Or.inl (by decide +kernel)

def cell2847 : QuadraticCell :=
  ⟨24, ![0, 11, 12, 18, 20], ![12, 276, 300, 444, 492], 13089970/10^8, 181545716/10^8⟩
theorem cell2847_ok : cell2847.linearCheck = true ∨ cell2847.check = true :=
  Or.inr (by decide +kernel)

def cell2848 : QuadraticCell :=
  ⟨24, ![0, 11, 12, 18, 21], ![12, 276, 300, 444, 516], 13089970/10^8, 174051545/10^8⟩
theorem cell2848_ok : cell2848.linearCheck = true ∨ cell2848.check = true :=
  Or.inl (by decide +kernel)

def cell2849 : QuadraticCell :=
  ⟨24, ![0, 11, 12, 19, 20], ![12, 276, 300, 468, 492], 13089970/10^8, 187553675/10^8⟩
theorem cell2849_ok : cell2849.linearCheck = true ∨ cell2849.check = true :=
  Or.inr (by decide +kernel)

def cell2850 : QuadraticCell :=
  ⟨24, ![0, 11, 12, 19, 21], ![12, 276, 300, 468, 516], 13089970/10^8, 183553367/10^8⟩
theorem cell2850_ok : cell2850.linearCheck = true ∨ cell2850.check = true :=
  Or.inr (by decide +kernel)

def cell2851 : QuadraticCell :=
  ⟨24, ![0, 11, 12, 20, 20], ![12, 276, 300, 492, 492], 13089970/10^8, 190360944/10^8⟩
theorem cell2851_ok : cell2851.linearCheck = true ∨ cell2851.check = true :=
  Or.inr (by decide +kernel)

def cell2852 : QuadraticCell :=
  ⟨24, ![0, 11, 12, 20, 21], ![12, 276, 300, 492, 516], 13089970/10^8, 189919118/10^8⟩
theorem cell2852_ok : cell2852.linearCheck = true ∨ cell2852.check = true :=
  Or.inr (by decide +kernel)

def cell2853 : QuadraticCell :=
  ⟨24, ![0, 11, 12, 20, 22], ![12, 276, 300, 492, 540], 13089970/10^8, 186235813/10^8⟩
theorem cell2853_ok : cell2853.linearCheck = true ∨ cell2853.check = true :=
  Or.inr (by decide +kernel)

def cell2854 : QuadraticCell :=
  ⟨24, ![0, 11, 12, 21, 21], ![12, 276, 300, 516, 516], 13089970/10^8, 193039427/10^8⟩
theorem cell2854_ok : cell2854.linearCheck = true ∨ cell2854.check = true :=
  Or.inr (by decide +kernel)

def cell2855 : QuadraticCell :=
  ⟨24, ![0, 11, 12, 21, 22], ![12, 276, 300, 516, 540], 13089970/10^8, 192860707/10^8⟩
theorem cell2855_ok : cell2855.linearCheck = true ∨ cell2855.check = true :=
  Or.inr (by decide +kernel)

def cell2856 : QuadraticCell :=
  ⟨24, ![0, 11, 12, 22, 22], ![12, 276, 300, 540, 540], 13089970/10^8, 196186776/10^8⟩
theorem cell2856_ok : cell2856.linearCheck = true ∨ cell2856.check = true :=
  Or.inr (by decide +kernel)

def cell2857 : QuadraticCell :=
  ⟨24, ![0, 11, 13, 13, 13], ![12, 276, 324, 324, 324], 13089970/10^8, 198127954/10^8⟩
theorem cell2857_ok : cell2857.linearCheck = true ∨ cell2857.check = true :=
  Or.inr (by decide +kernel)

def cell2858 : QuadraticCell :=
  ⟨24, ![0, 11, 13, 13, 14], ![12, 276, 324, 324, 348], 13089970/10^8, 198297451/10^8⟩
theorem cell2858_ok : cell2858.linearCheck = true ∨ cell2858.check = true :=
  Or.inr (by decide +kernel)

def cell2859 : QuadraticCell :=
  ⟨24, ![0, 11, 13, 13, 15], ![12, 276, 324, 324, 372], 13089970/10^8, 195074184/10^8⟩
theorem cell2859_ok : cell2859.linearCheck = true ∨ cell2859.check = true :=
  Or.inr (by decide +kernel)

def cell2860 : QuadraticCell :=
  ⟨24, ![0, 11, 13, 13, 16], ![12, 276, 324, 324, 396], 13089970/10^8, 188513312/10^8⟩
theorem cell2860_ok : cell2860.linearCheck = true ∨ cell2860.check = true :=
  Or.inr (by decide +kernel)

def cell2861 : QuadraticCell :=
  ⟨24, ![0, 11, 13, 13, 17], ![12, 276, 324, 324, 420], 13089970/10^8, 178727112/10^8⟩
theorem cell2861_ok : cell2861.linearCheck = true ∨ cell2861.check = true :=
  Or.inl (by decide +kernel)

def cell2862 : QuadraticCell :=
  ⟨24, ![0, 11, 13, 14, 14], ![12, 276, 324, 348, 348], 13089970/10^8, 201871343/10^8⟩
theorem cell2862_ok : cell2862.linearCheck = true ∨ cell2862.check = true :=
  Or.inr (by decide +kernel)

def cell2863 : QuadraticCell :=
  ⟨24, ![0, 11, 13, 14, 15], ![12, 276, 324, 348, 372], 13089970/10^8, 201991639/10^8⟩
theorem cell2863_ok : cell2863.linearCheck = true ∨ cell2863.check = true :=
  Or.inr (by decide +kernel)

def cell2864 : QuadraticCell :=
  ⟨24, ![0, 11, 13, 14, 16], ![12, 276, 324, 348, 396], 13089970/10^8, 198656280/10^8⟩
theorem cell2864_ok : cell2864.linearCheck = true ∨ cell2864.check = true :=
  Or.inr (by decide +kernel)

def cell2865 : QuadraticCell :=
  ⟨24, ![0, 11, 13, 14, 17], ![12, 276, 324, 348, 420], 13089970/10^8, 191922361/10^8⟩
theorem cell2865_ok : cell2865.linearCheck = true ∨ cell2865.check = true :=
  Or.inr (by decide +kernel)

def cell2866 : QuadraticCell :=
  ⟨24, ![0, 11, 13, 14, 18], ![12, 276, 324, 348, 444], 13089970/10^8, 181905156/10^8⟩
theorem cell2866_ok : cell2866.linearCheck = true ∨ cell2866.check = true :=
  Or.inr (by decide +kernel)

def cell2867 : QuadraticCell :=
  ⟨24, ![0, 11, 13, 14, 19], ![12, 276, 324, 348, 468], 13089970/10^8, 168776160/10^8⟩
theorem cell2867_ok : cell2867.linearCheck = true ∨ cell2867.check = true :=
  Or.inl (by decide +kernel)

def cell2868 : QuadraticCell :=
  ⟨24, ![0, 11, 13, 14, 20], ![12, 276, 324, 348, 492], 13089970/10^8, 152760184/10^8⟩
theorem cell2868_ok : cell2868.linearCheck = true ∨ cell2868.check = true :=
  Or.inl (by decide +kernel)

def cell2869 : QuadraticCell :=
  ⟨24, ![0, 11, 13, 14, 21], ![12, 276, 324, 348, 516], 13089970/10^8, 134131560/10^8⟩
theorem cell2869_ok : cell2869.linearCheck = true ∨ cell2869.check = true :=
  Or.inl (by decide +kernel)

def cell2870 : QuadraticCell :=
  ⟨24, ![0, 11, 13, 15, 19], ![12, 276, 324, 372, 468], 13089970/10^8, 184496824/10^8⟩
theorem cell2870_ok : cell2870.linearCheck = true ∨ cell2870.check = true :=
  Or.inr (by decide +kernel)

def cell2871 : QuadraticCell :=
  ⟨24, ![0, 11, 13, 15, 20], ![12, 276, 324, 372, 492], 13089970/10^8, 171003279/10^8⟩
theorem cell2871_ok : cell2871.linearCheck = true ∨ cell2871.check = true :=
  Or.inl (by decide +kernel)

def cell2872 : QuadraticCell :=
  ⟨24, ![0, 11, 13, 15, 21], ![12, 276, 324, 372, 516], 13089970/10^8, 154588883/10^8⟩
theorem cell2872_ok : cell2872.linearCheck = true ∨ cell2872.check = true :=
  Or.inl (by decide +kernel)

def cell2873 : QuadraticCell :=
  ⟨24, ![0, 11, 13, 16, 20], ![12, 276, 324, 396, 492], 13089970/10^8, 186353010/10^8⟩
theorem cell2873_ok : cell2873.linearCheck = true ∨ cell2873.check = true :=
  Or.inr (by decide +kernel)

def cell2874 : QuadraticCell :=
  ⟨24, ![0, 11, 13, 16, 21], ![12, 276, 324, 396, 516], 13089970/10^8, 172440737/10^8⟩
theorem cell2874_ok : cell2874.linearCheck = true ∨ cell2874.check = true :=
  Or.inl (by decide +kernel)

def cell2875 : QuadraticCell :=
  ⟨24, ![0, 11, 13, 17, 21], ![12, 276, 324, 420, 516], 13089970/10^8, 187370420/10^8⟩
theorem cell2875_ok : cell2875.linearCheck = true ∨ cell2875.check = true :=
  Or.inr (by decide +kernel)

def cell2876 : QuadraticCell :=
  ⟨24, ![0, 11, 14, 14, 20], ![12, 276, 348, 348, 492], 13089970/10^8, 174996281/10^8⟩
theorem cell2876_ok : cell2876.linearCheck = true ∨ cell2876.check = true :=
  Or.inl (by decide +kernel)

def cell2877 : QuadraticCell :=
  ⟨24, ![0, 11, 14, 14, 21], ![12, 276, 348, 348, 516], 13089970/10^8, 157881405/10^8⟩
theorem cell2877_ok : cell2877.linearCheck = true ∨ cell2877.check = true :=
  Or.inl (by decide +kernel)

def cell2878 : QuadraticCell :=
  ⟨24, ![0, 11, 14, 15, 21], ![12, 276, 348, 372, 516], 13089970/10^8, 179302845/10^8⟩
theorem cell2878_ok : cell2878.linearCheck = true ∨ cell2878.check = true :=
  Or.inl (by decide +kernel)

def cell2879 : QuadraticCell :=
  ⟨24, ![0, 11, 17, 18, 19], ![12, 276, 420, 444, 468], 13089970/10^8, 298523554/10^8⟩
theorem cell2879_ok : cell2879.linearCheck = true ∨ cell2879.check = true :=
  Or.inr (by decide +kernel)

def cell2880 : QuadraticCell :=
  ⟨24, ![0, 11, 17, 18, 20], ![12, 276, 420, 444, 492], 13089970/10^8, 298568209/10^8⟩
theorem cell2880_ok : cell2880.linearCheck = true ∨ cell2880.check = true :=
  Or.inr (by decide +kernel)

def cell2881 : QuadraticCell :=
  ⟨24, ![0, 11, 17, 19, 19], ![12, 276, 420, 468, 468], 13089970/10^8, 305279698/10^8⟩
theorem cell2881_ok : cell2881.linearCheck = true ∨ cell2881.check = true :=
  Or.inr (by decide +kernel)

def cell2882 : QuadraticCell :=
  ⟨24, ![0, 11, 17, 19, 20], ![12, 276, 420, 468, 492], 13089970/10^8, 307471758/10^8⟩
theorem cell2882_ok : cell2882.linearCheck = true ∨ cell2882.check = true :=
  Or.inr (by decide +kernel)

def cell2883 : QuadraticCell :=
  ⟨24, ![0, 11, 17, 19, 21], ![12, 276, 420, 468, 516], 13089970/10^8, 305048093/10^8⟩
theorem cell2883_ok : cell2883.linearCheck = true ∨ cell2883.check = true :=
  Or.inr (by decide +kernel)

def cell2884 : QuadraticCell :=
  ⟨24, ![0, 12, 12, 12, 14], ![12, 300, 300, 300, 348], 13089970/10^8, 197778045/10^8⟩
theorem cell2884_ok : cell2884.linearCheck = true ∨ cell2884.check = true :=
  Or.inr (by decide +kernel)

def cell2885 : QuadraticCell :=
  ⟨24, ![0, 12, 12, 12, 15], ![12, 300, 300, 300, 372], 13089970/10^8, 190922100/10^8⟩
theorem cell2885_ok : cell2885.linearCheck = true ∨ cell2885.check = true :=
  Or.inr (by decide +kernel)

def cell2886 : QuadraticCell :=
  ⟨24, ![0, 12, 12, 12, 16], ![12, 300, 300, 300, 396], 13089970/10^8, 180799715/10^8⟩
theorem cell2886_ok : cell2886.linearCheck = true ∨ cell2886.check = true :=
  Or.inr (by decide +kernel)

def cell2887 : QuadraticCell :=
  ⟨24, ![0, 12, 12, 12, 17], ![12, 300, 300, 300, 420], 13089970/10^8, 167584138/10^8⟩
theorem cell2887_ok : cell2887.linearCheck = true ∨ cell2887.check = true :=
  Or.inl (by decide +kernel)

def cell2888 : QuadraticCell :=
  ⟨24, ![0, 12, 12, 13, 14], ![12, 300, 300, 324, 348], 13089970/10^8, 204411317/10^8⟩
theorem cell2888_ok : cell2888.linearCheck = true ∨ cell2888.check = true :=
  Or.inr (by decide +kernel)

def cell2889 : QuadraticCell :=
  ⟨24, ![0, 12, 12, 13, 15], ![12, 300, 300, 324, 372], 13089970/10^8, 200747214/10^8⟩
theorem cell2889_ok : cell2889.linearCheck = true ∨ cell2889.check = true :=
  Or.inr (by decide +kernel)

def cell2890 : QuadraticCell :=
  ⟨24, ![0, 12, 12, 13, 16], ![12, 300, 300, 324, 396], 13089970/10^8, 193650447/10^8⟩
theorem cell2890_ok : cell2890.linearCheck = true ∨ cell2890.check = true :=
  Or.inr (by decide +kernel)

def cell2891 : QuadraticCell :=
  ⟨24, ![0, 12, 12, 13, 17], ![12, 300, 300, 324, 420], 13089970/10^8, 183242696/10^8⟩
theorem cell2891_ok : cell2891.linearCheck = true ∨ cell2891.check = true :=
  Or.inr (by decide +kernel)

def cell2892 : QuadraticCell :=
  ⟨24, ![0, 12, 12, 14, 14], ![12, 300, 300, 348, 348], 13089970/10^8, 207552368/10^8⟩
theorem cell2892_ok : cell2892.linearCheck = true ∨ cell2892.check = true :=
  Or.inr (by decide +kernel)

def cell2893 : QuadraticCell :=
  ⟨24, ![0, 12, 12, 14, 18], ![12, 300, 300, 348, 444], 13089970/10^8, 185027209/10^8⟩
theorem cell2893_ok : cell2893.linearCheck = true ∨ cell2893.check = true :=
  Or.inr (by decide +kernel)

def cell2894 : QuadraticCell :=
  ⟨24, ![0, 12, 12, 14, 19], ![12, 300, 300, 348, 468], 13089970/10^8, 171108775/10^8⟩
theorem cell2894_ok : cell2894.linearCheck = true ∨ cell2894.check = true :=
  Or.inl (by decide +kernel)

def cell2895 : QuadraticCell :=
  ⟨24, ![0, 12, 12, 15, 19], ![12, 300, 300, 372, 468], 13089970/10^8, 186051868/10^8⟩
theorem cell2895_ok : cell2895.linearCheck = true ∨ cell2895.check = true :=
  Or.inr (by decide +kernel)

def cell2896 : QuadraticCell :=
  ⟨24, ![0, 12, 12, 16, 21], ![12, 300, 300, 396, 516], 13089970/10^8, 171518939/10^8⟩
theorem cell2896_ok : cell2896.linearCheck = true ∨ cell2896.check = true :=
  Or.inl (by decide +kernel)

def cell2897 : QuadraticCell :=
  ⟨24, ![0, 12, 12, 17, 21], ![12, 300, 300, 420, 516], 13089970/10^8, 185639142/10^8⟩
theorem cell2897_ok : cell2897.linearCheck = true ∨ cell2897.check = true :=
  Or.inr (by decide +kernel)

def cell2898 : QuadraticCell :=
  ⟨24, ![0, 12, 12, 18, 22], ![12, 300, 300, 444, 540], 13089970/10^8, 184224616/10^8⟩
theorem cell2898_ok : cell2898.linearCheck = true ∨ cell2898.check = true :=
  Or.inr (by decide +kernel)

def cell2899 : QuadraticCell :=
  ⟨24, ![0, 12, 12, 22, 22], ![12, 300, 300, 540, 540], 13089970/10^8, 206119548/10^8⟩
theorem cell2899_ok : cell2899.linearCheck = true ∨ cell2899.check = true :=
  Or.inr (by decide +kernel)

def cell2900 : QuadraticCell :=
  ⟨24, ![0, 12, 16, 18, 18], ![12, 300, 396, 444, 444], 13089970/10^8, 303658353/10^8⟩
theorem cell2900_ok : cell2900.linearCheck = true ∨ cell2900.check = true :=
  Or.inr (by decide +kernel)

def cell2901 : QuadraticCell :=
  ⟨24, ![0, 12, 16, 18, 19], ![12, 300, 396, 444, 468], 13089970/10^8, 305600530/10^8⟩
theorem cell2901_ok : cell2901.linearCheck = true ∨ cell2901.check = true :=
  Or.inr (by decide +kernel)

def cell2902 : QuadraticCell :=
  ⟨24, ![0, 12, 16, 19, 19], ![12, 300, 396, 468, 468], 13089970/10^8, 309738502/10^8⟩
theorem cell2902_ok : cell2902.linearCheck = true ∨ cell2902.check = true :=
  Or.inr (by decide +kernel)

def cell2903 : QuadraticCell :=
  ⟨24, ![0, 12, 16, 19, 20], ![12, 300, 396, 468, 492], 13089970/10^8, 309250515/10^8⟩
theorem cell2903_ok : cell2903.linearCheck = true ∨ cell2903.check = true :=
  Or.inr (by decide +kernel)

def cell2904 : QuadraticCell :=
  ⟨24, ![0, 12, 16, 19, 21], ![12, 300, 396, 468, 516], 13089970/10^8, 304148141/10^8⟩
theorem cell2904_ok : cell2904.linearCheck = true ∨ cell2904.check = true :=
  Or.inr (by decide +kernel)

def cell2905 : QuadraticCell :=
  ⟨24, ![0, 12, 16, 20, 20], ![12, 300, 396, 492, 492], 13089970/10^8, 310961073/10^8⟩
theorem cell2905_ok : cell2905.linearCheck = true ∨ cell2905.check = true :=
  Or.inl (by decide +kernel)

def cell2906 : QuadraticCell :=
  ⟨24, ![0, 12, 16, 20, 21], ![12, 300, 396, 492, 516], 13089970/10^8, 308031694/10^8⟩
theorem cell2906_ok : cell2906.linearCheck = true ∨ cell2906.check = true :=
  Or.inr (by decide +kernel)

def cell2907 : QuadraticCell :=
  ⟨24, ![0, 12, 16, 21, 21], ![12, 300, 396, 516, 516], 13089970/10^8, 307299898/10^8⟩
theorem cell2907_ok : cell2907.linearCheck = true ∨ cell2907.check = true :=
  Or.inr (by decide +kernel)

def cell2908 : QuadraticCell :=
  ⟨24, ![0, 12, 17, 17, 17], ![12, 300, 420, 420, 420], 13089970/10^8, 303592537/10^8⟩
theorem cell2908_ok : cell2908.linearCheck = true ∨ cell2908.check = true :=
  Or.inr (by decide +kernel)

def cell2909 : QuadraticCell :=
  ⟨24, ![0, 12, 17, 17, 18], ![12, 300, 420, 420, 444], 13089970/10^8, 309881444/10^8⟩
theorem cell2909_ok : cell2909.linearCheck = true ∨ cell2909.check = true :=
  Or.inr (by decide +kernel)

def cell2910 : QuadraticCell :=
  ⟨24, ![0, 12, 17, 17, 19], ![12, 300, 420, 420, 468], 13089970/10^8, 311566425/10^8⟩
theorem cell2910_ok : cell2910.linearCheck = true ∨ cell2910.check = true :=
  Or.inl (by decide +kernel)

def cell2911 : QuadraticCell :=
  ⟨24, ![0, 12, 17, 17, 20], ![12, 300, 420, 420, 492], 13089970/10^8, 308607279/10^8⟩
theorem cell2911_ok : cell2911.linearCheck = true ∨ cell2911.check = true :=
  Or.inr (by decide +kernel)

def cell2912 : QuadraticCell :=
  ⟨24, ![0, 12, 17, 18, 18], ![12, 300, 420, 444, 444], 13089970/10^8, 318194213/10^8⟩
theorem cell2912_ok : cell2912.linearCheck = true ∨ cell2912.check = true :=
  Or.inl (by decide +kernel)

def cell2913 : QuadraticCell :=
  ⟨24, ![0, 12, 17, 18, 19], ![12, 300, 420, 444, 468], 13089970/10^8, 321886952/10^8⟩
theorem cell2913_ok : cell2913.linearCheck = true ∨ cell2913.check = true :=
  Or.inl (by decide +kernel)

def cell2914 : QuadraticCell :=
  ⟨24, ![0, 12, 17, 18, 20], ![12, 300, 420, 444, 492], 13089970/10^8, 320868180/10^8⟩
theorem cell2914_ok : cell2914.linearCheck = true ∨ cell2914.check = true :=
  Or.inl (by decide +kernel)

def cell2915 : QuadraticCell :=
  ⟨24, ![0, 12, 17, 18, 21], ![12, 300, 420, 444, 516], 13089970/10^8, 315163004/10^8⟩
theorem cell2915_ok : cell2915.linearCheck = true ∨ cell2915.check = true :=
  Or.inl (by decide +kernel)

def cell2916 : QuadraticCell :=
  ⟨24, ![0, 12, 17, 19, 19], ![12, 300, 420, 468, 468], 13089970/10^8, 327624525/10^8⟩
theorem cell2916_ok : cell2916.linearCheck = true ∨ cell2916.check = true :=
  Or.inl (by decide +kernel)

def cell2917 : QuadraticCell :=
  ⟨24, ![0, 12, 17, 19, 20], ![12, 300, 420, 468, 492], 13089970/10^8, 328632825/10^8⟩
theorem cell2917_ok : cell2917.linearCheck = true ∨ cell2917.check = true :=
  Or.inl (by decide +kernel)

def cell2918 : QuadraticCell :=
  ⟨24, ![0, 12, 17, 19, 21], ![12, 300, 420, 468, 516], 13089970/10^8, 324886485/10^8⟩
theorem cell2918_ok : cell2918.linearCheck = true ∨ cell2918.check = true :=
  Or.inl (by decide +kernel)

def cell2919 : QuadraticCell :=
  ⟨24, ![0, 12, 17, 19, 22], ![12, 300, 420, 468, 540], 13089970/10^8, 316480268/10^8⟩
theorem cell2919_ok : cell2919.linearCheck = true ∨ cell2919.check = true :=
  Or.inl (by decide +kernel)

def cell2920 : QuadraticCell :=
  ⟨24, ![0, 12, 17, 20, 20], ![12, 300, 420, 492, 492], 13089970/10^8, 331698967/10^8⟩
theorem cell2920_ok : cell2920.linearCheck = true ∨ cell2920.check = true :=
  Or.inl (by decide +kernel)

def cell2921 : QuadraticCell :=
  ⟨24, ![0, 12, 17, 20, 21], ![12, 300, 420, 492, 516], 13089970/10^8, 329988521/10^8⟩
theorem cell2921_ok : cell2921.linearCheck = true ∨ cell2921.check = true :=
  Or.inl (by decide +kernel)

def cell2922 : QuadraticCell :=
  ⟨24, ![0, 12, 17, 21, 21], ![12, 300, 420, 516, 516], 13089970/10^8, 330338630/10^8⟩
theorem cell2922_ok : cell2922.linearCheck = true ∨ cell2922.check = true :=
  Or.inl (by decide +kernel)

def cell2923 : QuadraticCell :=
  ⟨24, ![0, 12, 18, 18, 18], ![12, 300, 444, 444, 444], 13089970/10^8, 328377179/10^8⟩
theorem cell2923_ok : cell2923.linearCheck = true ∨ cell2923.check = true :=
  Or.inl (by decide +kernel)

def cell2924 : QuadraticCell :=
  ⟨24, ![0, 12, 18, 18, 19], ![12, 300, 444, 444, 468], 13089970/10^8, 333933750/10^8⟩
theorem cell2924_ok : cell2924.linearCheck = true ∨ cell2924.check = true :=
  Or.inl (by decide +kernel)

def cell2925 : QuadraticCell :=
  ⟨24, ![0, 12, 18, 18, 20], ![12, 300, 444, 444, 492], 13089970/10^8, 334719722/10^8⟩
theorem cell2925_ok : cell2925.linearCheck = true ∨ cell2925.check = true :=
  Or.inl (by decide +kernel)

def cell2926 : QuadraticCell :=
  ⟨24, ![0, 12, 18, 18, 21], ![12, 300, 444, 444, 516], 13089970/10^8, 330714962/10^8⟩
theorem cell2926_ok : cell2926.linearCheck = true ∨ cell2926.check = true :=
  Or.inl (by decide +kernel)

def cell2927 : QuadraticCell :=
  ⟨24, ![0, 12, 18, 19, 19], ![12, 300, 444, 468, 468], 13089970/10^8, 341401368/10^8⟩
theorem cell2927_ok : cell2927.linearCheck = true ∨ cell2927.check = true :=
  Or.inl (by decide +kernel)

def cell2928 : QuadraticCell :=
  ⟨24, ![0, 12, 18, 19, 20], ![12, 300, 444, 468, 492], 13089970/10^8, 344088596/10^8⟩
theorem cell2928_ok : cell2928.linearCheck = true ∨ cell2928.check = true :=
  Or.inl (by decide +kernel)

def cell2929 : QuadraticCell :=
  ⟨24, ![0, 12, 18, 19, 21], ![12, 300, 444, 468, 516], 13089970/10^8, 341924582/10^8⟩
theorem cell2929_ok : cell2929.linearCheck = true ∨ cell2929.check = true :=
  Or.inl (by decide +kernel)

def cell2930 : QuadraticCell :=
  ⟨24, ![0, 12, 19, 19, 19], ![12, 300, 468, 468, 468], 13089970/10^8, 350657961/10^8⟩
theorem cell2930_ok : cell2930.linearCheck = true ∨ cell2930.check = true :=
  Or.inl (by decide +kernel)

def cell2931 : QuadraticCell :=
  ⟨24, ![0, 12, 19, 19, 20], ![12, 300, 468, 468, 492], 13089970/10^8, 355133213/10^8⟩
theorem cell2931_ok : cell2931.linearCheck = true ∨ cell2931.check = true :=
  Or.inl (by decide +kernel)

def cell2932 : QuadraticCell :=
  ⟨24, ![0, 12, 19, 19, 21], ![12, 300, 468, 468, 516], 13089970/10^8, 354704694/10^8⟩
theorem cell2932_ok : cell2932.linearCheck = true ∨ cell2932.check = true :=
  Or.inl (by decide +kernel)

def cell2933 : QuadraticCell :=
  ⟨24, ![0, 13, 15, 17, 17], ![12, 324, 372, 420, 420], 13089970/10^8, 303484993/10^8⟩
theorem cell2933_ok : cell2933.linearCheck = true ∨ cell2933.check = true :=
  Or.inr (by decide +kernel)

def cell2934 : QuadraticCell :=
  ⟨24, ![0, 13, 15, 17, 18], ![12, 324, 372, 420, 444], 13089970/10^8, 306295763/10^8⟩
theorem cell2934_ok : cell2934.linearCheck = true ∨ cell2934.check = true :=
  Or.inr (by decide +kernel)

def cell2935 : QuadraticCell :=
  ⟨24, ![0, 13, 15, 18, 18], ![12, 324, 372, 444, 444], 13089970/10^8, 311278034/10^8⟩
theorem cell2935_ok : cell2935.linearCheck = true ∨ cell2935.check = true :=
  Or.inl (by decide +kernel)

def cell2936 : QuadraticCell :=
  ⟨24, ![0, 13, 15, 18, 19], ![12, 324, 372, 444, 468], 13089970/10^8, 311630455/10^8⟩
theorem cell2936_ok : cell2936.linearCheck = true ∨ cell2936.check = true :=
  Or.inl (by decide +kernel)

def cell2937 : QuadraticCell :=
  ⟨24, ![0, 13, 15, 18, 20], ![12, 324, 372, 444, 492], 13089970/10^8, 307344613/10^8⟩
theorem cell2937_ok : cell2937.linearCheck = true ∨ cell2937.check = true :=
  Or.inr (by decide +kernel)

def cell2938 : QuadraticCell :=
  ⟨24, ![0, 13, 15, 19, 19], ![12, 324, 372, 468, 468], 13089970/10^8, 314159248/10^8⟩
theorem cell2938_ok : cell2938.linearCheck = true ∨ cell2938.check = true :=
  Or.inl (by decide +kernel)

def cell2939 : QuadraticCell :=
  ⟨24, ![0, 13, 15, 19, 20], ![12, 324, 372, 468, 492], 13089970/10^8, 312025205/10^8⟩
theorem cell2939_ok : cell2939.linearCheck = true ∨ cell2939.check = true :=
  Or.inl (by decide +kernel)

def cell2940 : QuadraticCell :=
  ⟨24, ![0, 13, 15, 20, 20], ![12, 324, 372, 492, 492], 13089970/10^8, 312067928/10^8⟩
theorem cell2940_ok : cell2940.linearCheck = true ∨ cell2940.check = true :=
  Or.inl (by decide +kernel)

def cell2941 : QuadraticCell :=
  ⟨24, ![0, 13, 15, 20, 21], ![12, 324, 372, 492, 516], 13089970/10^8, 307471758/10^8⟩
theorem cell2941_ok : cell2941.linearCheck = true ∨ cell2941.check = true :=
  Or.inr (by decide +kernel)

def cell2942 : QuadraticCell :=
  ⟨24, ![0, 13, 15, 21, 21], ![12, 324, 372, 516, 516], 13089970/10^8, 305048093/10^8⟩
theorem cell2942_ok : cell2942.linearCheck = true ∨ cell2942.check = true :=
  Or.inr (by decide +kernel)

def cell2943 : QuadraticCell :=
  ⟨24, ![0, 13, 16, 16, 16], ![12, 324, 396, 396, 396], 13089970/10^8, 302486679/10^8⟩
theorem cell2943_ok : cell2943.linearCheck = true ∨ cell2943.check = true :=
  Or.inr (by decide +kernel)

def cell2944 : QuadraticCell :=
  ⟨24, ![0, 13, 16, 16, 17], ![12, 324, 396, 396, 420], 13089970/10^8, 309612423/10^8⟩
theorem cell2944_ok : cell2944.linearCheck = true ∨ cell2944.check = true :=
  Or.inr (by decide +kernel)

def cell2945 : QuadraticCell :=
  ⟨24, ![0, 13, 16, 16, 18], ![12, 324, 396, 396, 444], 13089970/10^8, 312150036/10^8⟩
theorem cell2945_ok : cell2945.linearCheck = true ∨ cell2945.check = true :=
  Or.inl (by decide +kernel)

def cell2946 : QuadraticCell :=
  ⟨24, ![0, 13, 16, 16, 19], ![12, 324, 396, 396, 468], 13089970/10^8, 310038779/10^8⟩
theorem cell2946_ok : cell2946.linearCheck = true ∨ cell2946.check = true :=
  Or.inr (by decide +kernel)

def cell2947 : QuadraticCell :=
  ⟨24, ![0, 13, 16, 17, 17], ![12, 324, 396, 420, 420], 13089970/10^8, 318723204/10^8⟩
theorem cell2947_ok : cell2947.linearCheck = true ∨ cell2947.check = true :=
  Or.inl (by decide +kernel)

def cell2948 : QuadraticCell :=
  ⟨24, ![0, 13, 16, 17, 18], ![12, 324, 396, 420, 444], 13089970/10^8, 323231803/10^8⟩
theorem cell2948_ok : cell2948.linearCheck = true ∨ cell2948.check = true :=
  Or.inl (by decide +kernel)

def cell2949 : QuadraticCell :=
  ⟨24, ![0, 13, 16, 17, 19], ![12, 324, 396, 420, 468], 13089970/10^8, 323025637/10^8⟩
theorem cell2949_ok : cell2949.linearCheck = true ∨ cell2949.check = true :=
  Or.inl (by decide +kernel)

def cell2950 : QuadraticCell :=
  ⟨24, ![0, 13, 16, 17, 20], ![12, 324, 396, 420, 492], 13089970/10^8, 318109812/10^8⟩
theorem cell2950_ok : cell2950.linearCheck = true ∨ cell2950.check = true :=
  Or.inl (by decide +kernel)

def cell2951 : QuadraticCell :=
  ⟨24, ![0, 13, 16, 18, 18], ![12, 324, 396, 444, 444], 13089970/10^8, 329751547/10^8⟩
theorem cell2951_ok : cell2951.linearCheck = true ∨ cell2951.check = true :=
  Or.inl (by decide +kernel)

def cell2952 : QuadraticCell :=
  ⟨24, ![0, 13, 16, 18, 19], ![12, 324, 396, 444, 468], 13089970/10^8, 331540905/10^8⟩
theorem cell2952_ok : cell2952.linearCheck = true ∨ cell2952.check = true :=
  Or.inl (by decide +kernel)

def cell2953 : QuadraticCell :=
  ⟨24, ![0, 13, 16, 18, 20], ![12, 324, 396, 444, 492], 13089970/10^8, 328554449/10^8⟩
theorem cell2953_ok : cell2953.linearCheck = true ∨ cell2953.check = true :=
  Or.inl (by decide +kernel)

def cell2954 : QuadraticCell :=
  ⟨24, ![0, 13, 16, 18, 21], ![12, 324, 396, 444, 516], 13089970/10^8, 320868180/10^8⟩
theorem cell2954_ok : cell2954.linearCheck = true ∨ cell2954.check = true :=
  Or.inl (by decide +kernel)

def cell2955 : QuadraticCell :=
  ⟨24, ![0, 13, 16, 19, 19], ![12, 324, 396, 468, 468], 13089970/10^8, 335358953/10^8⟩
theorem cell2955_ok : cell2955.linearCheck = true ∨ cell2955.check = true :=
  Or.inl (by decide +kernel)

def cell2956 : QuadraticCell :=
  ⟨24, ![0, 13, 16, 19, 20], ![12, 324, 396, 468, 492], 13089970/10^8, 334381229/10^8⟩
theorem cell2956_ok : cell2956.linearCheck = true ∨ cell2956.check = true :=
  Or.inl (by decide +kernel)

def cell2957 : QuadraticCell :=
  ⟨24, ![0, 13, 16, 19, 21], ![12, 324, 396, 468, 516], 13089970/10^8, 328632825/10^8⟩
theorem cell2957_ok : cell2957.linearCheck = true ∨ cell2957.check = true :=
  Or.inl (by decide +kernel)

def cell2958 : QuadraticCell :=
  ⟨24, ![0, 13, 16, 19, 22], ![12, 324, 396, 468, 540], 13089970/10^8, 318263320/10^8⟩
theorem cell2958_ok : cell2958.linearCheck = true ∨ cell2958.check = true :=
  Or.inl (by decide +kernel)

def cell2959 : QuadraticCell :=
  ⟨24, ![0, 13, 16, 20, 20], ![12, 324, 396, 492, 492], 13089970/10^8, 335438449/10^8⟩
theorem cell2959_ok : cell2959.linearCheck = true ∨ cell2959.check = true :=
  Or.inl (by decide +kernel)

def cell2960 : QuadraticCell :=
  ⟨24, ![0, 13, 16, 20, 21], ![12, 324, 396, 492, 516], 13089970/10^8, 331698967/10^8⟩
theorem cell2960_ok : cell2960.linearCheck = true ∨ cell2960.check = true :=
  Or.inl (by decide +kernel)

def cell2961 : QuadraticCell :=
  ⟨24, ![0, 13, 16, 21, 21], ![12, 324, 396, 516, 516], 13089970/10^8, 329988521/10^8⟩
theorem cell2961_ok : cell2961.linearCheck = true ∨ cell2961.check = true :=
  Or.inl (by decide +kernel)

def cell2962 : QuadraticCell :=
  ⟨24, ![0, 13, 17, 17, 17], ![12, 324, 420, 420, 420], 13089970/10^8, 329654480/10^8⟩
theorem cell2962_ok : cell2962.linearCheck = true ∨ cell2962.check = true :=
  Or.inl (by decide +kernel)

def cell2963 : QuadraticCell :=
  ⟨24, ![0, 13, 17, 17, 18], ![12, 324, 420, 420, 444], 13089970/10^8, 335980533/10^8⟩
theorem cell2963_ok : cell2963.linearCheck = true ∨ cell2963.check = true :=
  Or.inl (by decide +kernel)

def cell2964 : QuadraticCell :=
  ⟨24, ![0, 13, 17, 17, 19], ![12, 324, 420, 420, 468], 13089970/10^8, 337535252/10^8⟩
theorem cell2964_ok : cell2964.linearCheck = true ∨ cell2964.check = true :=
  Or.inl (by decide +kernel)

def cell2965 : QuadraticCell :=
  ⟨24, ![0, 13, 17, 17, 20], ![12, 324, 420, 420, 492], 13089970/10^8, 334278476/10^8⟩
theorem cell2965_ok : cell2965.linearCheck = true ∨ cell2965.check = true :=
  Or.inl (by decide +kernel)

def cell2966 : QuadraticCell :=
  ⟨24, ![0, 13, 17, 17, 21], ![12, 324, 420, 420, 516], 13089970/10^8, 326294627/10^8⟩
theorem cell2966_ok : cell2966.linearCheck = true ∨ cell2966.check = true :=
  Or.inl (by decide +kernel)

def cell2967 : QuadraticCell :=
  ⟨24, ![0, 13, 17, 18, 18], ![12, 324, 420, 444, 444], 13089970/10^8, 344175432/10^8⟩
theorem cell2967_ok : cell2967.linearCheck = true ∨ cell2967.check = true :=
  Or.inl (by decide +kernel)

def cell2968 : QuadraticCell :=
  ⟨24, ![0, 13, 17, 18, 19], ![12, 324, 420, 444, 468], 13089970/10^8, 347592262/10^8⟩
theorem cell2968_ok : cell2968.linearCheck = true ∨ cell2968.check = true :=
  Or.inl (by decide +kernel)

def cell2969 : QuadraticCell :=
  ⟨24, ![0, 13, 17, 18, 20], ![12, 324, 420, 444, 492], 13089970/10^8, 346139853/10^8⟩
theorem cell2969_ok : cell2969.linearCheck = true ∨ cell2969.check = true :=
  Or.inl (by decide +kernel)

def cell2970 : QuadraticCell :=
  ⟨24, ![0, 13, 17, 18, 21], ![12, 324, 420, 444, 516], 13089970/10^8, 339856801/10^8⟩
theorem cell2970_ok : cell2970.linearCheck = true ∨ cell2970.check = true :=
  Or.inl (by decide +kernel)

def cell2971 : QuadraticCell :=
  ⟨24, ![0, 13, 17, 18, 22], ![12, 324, 420, 444, 540], 13089970/10^8, 328912831/10^8⟩
theorem cell2971_ok : cell2971.linearCheck = true ∨ cell2971.check = true :=
  Or.inl (by decide +kernel)

def cell2972 : QuadraticCell :=
  ⟨24, ![0, 13, 17, 19, 19], ![12, 324, 420, 468, 468], 13089970/10^8, 352912171/10^8⟩
theorem cell2972_ok : cell2972.linearCheck = true ∨ cell2972.check = true :=
  Or.inl (by decide +kernel)

def cell2973 : QuadraticCell :=
  ⟨24, ![0, 13, 17, 19, 20], ![12, 324, 420, 468, 492], 13089970/10^8, 353349604/10^8⟩
theorem cell2973_ok : cell2973.linearCheck = true ∨ cell2973.check = true :=
  Or.inl (by decide +kernel)

def cell2974 : QuadraticCell :=
  ⟨24, ![0, 13, 17, 19, 21], ![12, 324, 420, 468, 516], 13089970/10^8, 348892754/10^8⟩
theorem cell2974_ok : cell2974.linearCheck = true ∨ cell2974.check = true :=
  Or.inl (by decide +kernel)

def cell2975 : QuadraticCell :=
  ⟨24, ![0, 13, 17, 19, 22], ![12, 324, 420, 468, 540], 13089970/10^8, 339662954/10^8⟩
theorem cell2975_ok : cell2975.linearCheck = true ∨ cell2975.check = true :=
  Or.inl (by decide +kernel)

def cell2976 : QuadraticCell :=
  ⟨24, ![0, 13, 17, 20, 20], ![12, 324, 420, 492, 492], 13089970/10^8, 355707538/10^8⟩
theorem cell2976_ok : cell2976.linearCheck = true ∨ cell2976.check = true :=
  Or.inl (by decide +kernel)

def cell2977 : QuadraticCell :=
  ⟨24, ![0, 13, 17, 20, 21], ![12, 324, 420, 492, 516], 13089970/10^8, 353149526/10^8⟩
theorem cell2977_ok : cell2977.linearCheck = true ∨ cell2977.check = true :=
  Or.inl (by decide +kernel)

def cell2978 : QuadraticCell :=
  ⟨24, ![0, 13, 17, 21, 21], ![12, 324, 420, 516, 516], 13089970/10^8, 352511405/10^8⟩
theorem cell2978_ok : cell2978.linearCheck = true ∨ cell2978.check = true :=
  Or.inl (by decide +kernel)

def cell2979 : QuadraticCell :=
  ⟨24, ![0, 13, 18, 18, 18], ![12, 324, 444, 444, 444], 13089970/10^8, 354109452/10^8⟩
theorem cell2979_ok : cell2979.linearCheck = true ∨ cell2979.check = true :=
  Or.inl (by decide +kernel)

def cell2980 : QuadraticCell :=
  ⟨24, ![0, 13, 18, 18, 19], ![12, 324, 444, 444, 468], 13089970/10^8, 359268259/10^8⟩
theorem cell2980_ok : cell2980.linearCheck = true ∨ cell2980.check = true :=
  Or.inl (by decide +kernel)

def cell2981 : QuadraticCell :=
  ⟨24, ![0, 13, 18, 18, 20], ![12, 324, 444, 444, 492], 13089970/10^8, 359508642/10^8⟩
theorem cell2981_ok : cell2981.linearCheck = true ∨ cell2981.check = true :=
  Or.inl (by decide +kernel)

def cell2982 : QuadraticCell :=
  ⟨24, ![0, 13, 18, 18, 21], ![12, 324, 444, 444, 516], 13089970/10^8, 354824003/10^8⟩
theorem cell2982_ok : cell2982.linearCheck = true ∨ cell2982.check = true :=
  Or.inl (by decide +kernel)

def cell2983 : QuadraticCell :=
  ⟨24, ![0, 13, 18, 19, 19], ![12, 324, 444, 468, 468], 13089970/10^8, 366219643/10^8⟩
theorem cell2983_ok : cell2983.linearCheck = true ∨ cell2983.check = true :=
  Or.inl (by decide +kernel)

def cell2984 : QuadraticCell :=
  ⟨24, ![0, 13, 18, 19, 20], ![12, 324, 444, 468, 492], 13089970/10^8, 368247380/10^8⟩
theorem cell2984_ok : cell2984.linearCheck = true ∨ cell2984.check = true :=
  Or.inl (by decide +kernel)

def cell2985 : QuadraticCell :=
  ⟨24, ![0, 13, 18, 19, 21], ![12, 324, 444, 468, 516], 13089970/10^8, 365294548/10^8⟩
theorem cell2985_ok : cell2985.linearCheck = true ∨ cell2985.check = true :=
  Or.inl (by decide +kernel)

def cell2986 : QuadraticCell :=
  ⟨24, ![0, 13, 19, 19, 19], ![12, 324, 468, 468, 468], 13089970/10^8, 374863893/10^8⟩
theorem cell2986_ok : cell2986.linearCheck = true ∨ cell2986.check = true :=
  Or.inl (by decide +kernel)

def cell2987 : QuadraticCell :=
  ⟨24, ![0, 13, 19, 19, 20], ![12, 324, 468, 468, 492], 13089970/10^8, 378587863/10^8⟩
theorem cell2987_ok : cell2987.linearCheck = true ∨ cell2987.check = true :=
  Or.inl (by decide +kernel)

def cell2988 : QuadraticCell :=
  ⟨24, ![0, 13, 19, 19, 21], ![12, 324, 468, 468, 516], 13089970/10^8, 377283856/10^8⟩
theorem cell2988_ok : cell2988.linearCheck = true ∨ cell2988.check = true :=
  Or.inl (by decide +kernel)

def cell2989 : QuadraticCell :=
  ⟨24, ![0, 14, 14, 16, 17], ![12, 348, 348, 396, 420], 13089970/10^8, 300427992/10^8⟩
theorem cell2989_ok : cell2989.linearCheck = true ∨ cell2989.check = true :=
  Or.inr (by decide +kernel)

def cell2990 : QuadraticCell :=
  ⟨24, ![0, 14, 14, 17, 17], ![12, 348, 348, 420, 420], 13089970/10^8, 307324716/10^8⟩
theorem cell2990_ok : cell2990.linearCheck = true ∨ cell2990.check = true :=
  Or.inr (by decide +kernel)

def cell2991 : QuadraticCell :=
  ⟨24, ![0, 14, 14, 17, 18], ![12, 348, 348, 420, 444], 13089970/10^8, 309645208/10^8⟩
theorem cell2991_ok : cell2991.linearCheck = true ∨ cell2991.check = true :=
  Or.inr (by decide +kernel)

def cell2992 : QuadraticCell :=
  ⟨24, ![0, 14, 14, 17, 19], ![12, 348, 348, 420, 468], 13089970/10^8, 307334400/10^8⟩
theorem cell2992_ok : cell2992.linearCheck = true ∨ cell2992.check = true :=
  Or.inr (by decide +kernel)

def cell2993 : QuadraticCell :=
  ⟨24, ![0, 14, 14, 18, 18], ![12, 348, 348, 444, 444], 13089970/10^8, 314125445/10^8⟩
theorem cell2993_ok : cell2993.linearCheck = true ∨ cell2993.check = true :=
  Or.inl (by decide +kernel)

def cell2994 : QuadraticCell :=
  ⟨24, ![0, 14, 14, 18, 19], ![12, 348, 348, 444, 468], 13089970/10^8, 313951588/10^8⟩
theorem cell2994_ok : cell2994.linearCheck = true ∨ cell2994.check = true :=
  Or.inl (by decide +kernel)

def cell2995 : QuadraticCell :=
  ⟨24, ![0, 14, 14, 18, 20], ![12, 348, 348, 444, 492], 13089970/10^8, 309127819/10^8⟩
theorem cell2995_ok : cell2995.linearCheck = true ∨ cell2995.check = true :=
  Or.inr (by decide +kernel)

def cell2996 : QuadraticCell :=
  ⟨24, ![0, 14, 14, 19, 19], ![12, 348, 348, 468, 468], 13089970/10^8, 315942036/10^8⟩
theorem cell2996_ok : cell2996.linearCheck = true ∨ cell2996.check = true :=
  Or.inl (by decide +kernel)

def cell2997 : QuadraticCell :=
  ⟨24, ![0, 14, 14, 19, 20], ![12, 348, 348, 468, 492], 13089970/10^8, 313257569/10^8⟩
theorem cell2997_ok : cell2997.linearCheck = true ∨ cell2997.check = true :=
  Or.inl (by decide +kernel)

def cell2998 : QuadraticCell :=
  ⟨24, ![0, 14, 14, 20, 20], ![12, 348, 348, 492, 492], 13089970/10^8, 312736639/10^8⟩
theorem cell2998_ok : cell2998.linearCheck = true ∨ cell2998.check = true :=
  Or.inl (by decide +kernel)

def cell2999 : QuadraticCell :=
  ⟨24, ![0, 14, 14, 20, 21], ![12, 348, 348, 492, 516], 13089970/10^8, 307577525/10^8⟩
theorem cell2999_ok : cell2999.linearCheck = true ∨ cell2999.check = true :=
  Or.inr (by decide +kernel)

def cell3000 : QuadraticCell :=
  ⟨24, ![0, 14, 14, 21, 21], ![12, 348, 348, 516, 516], 13089970/10^8, 304576147/10^8⟩
theorem cell3000_ok : cell3000.linearCheck = true ∨ cell3000.check = true :=
  Or.inr (by decide +kernel)

def cell3001 : QuadraticCell :=
  ⟨24, ![0, 14, 15, 15, 16], ![12, 348, 372, 372, 396], 13089970/10^8, 301575032/10^8⟩
theorem cell3001_ok : cell3001.linearCheck = true ∨ cell3001.check = true :=
  Or.inr (by decide +kernel)

def cell3002 : QuadraticCell :=
  ⟨24, ![0, 14, 15, 15, 17], ![12, 348, 372, 372, 420], 13089970/10^8, 306006331/10^8⟩
theorem cell3002_ok : cell3002.linearCheck = true ∨ cell3002.check = true :=
  Or.inr (by decide +kernel)

def cell3003 : QuadraticCell :=
  ⟨24, ![0, 14, 15, 16, 16], ![12, 348, 372, 396, 396], 13089970/10^8, 312431091/10^8⟩
theorem cell3003_ok : cell3003.linearCheck = true ∨ cell3003.check = true :=
  Or.inl (by decide +kernel)

def cell3004 : QuadraticCell :=
  ⟨24, ![0, 14, 15, 16, 17], ![12, 348, 372, 396, 420], 13089970/10^8, 318782193/10^8⟩
theorem cell3004_ok : cell3004.linearCheck = true ∨ cell3004.check = true :=
  Or.inl (by decide +kernel)

def cell3005 : QuadraticCell :=
  ⟨24, ![0, 14, 15, 16, 18], ![12, 348, 372, 396, 444], 13089970/10^8, 320469965/10^8⟩
theorem cell3005_ok : cell3005.linearCheck = true ∨ cell3005.check = true :=
  Or.inl (by decide +kernel)

def cell3006 : QuadraticCell :=
  ⟨24, ![0, 14, 15, 16, 19], ![12, 348, 372, 396, 468], 13089970/10^8, 317452984/10^8⟩
theorem cell3006_ok : cell3006.linearCheck = true ∨ cell3006.check = true :=
  Or.inl (by decide +kernel)

def cell3007 : QuadraticCell :=
  ⟨24, ![0, 14, 15, 17, 17], ![12, 348, 372, 420, 420], 13089970/10^8, 327099301/10^8⟩
theorem cell3007_ok : cell3007.linearCheck = true ∨ cell3007.check = true :=
  Or.inl (by decide +kernel)

def cell3008 : QuadraticCell :=
  ⟨24, ![0, 14, 15, 17, 18], ![12, 348, 372, 420, 444], 13089970/10^8, 330740669/10^8⟩
theorem cell3008_ok : cell3008.linearCheck = true ∨ cell3008.check = true :=
  Or.inl (by decide +kernel)

def cell3009 : QuadraticCell :=
  ⟨24, ![0, 14, 15, 17, 19], ![12, 348, 372, 420, 468], 13089970/10^8, 329613641/10^8⟩
theorem cell3009_ok : cell3009.linearCheck = true ∨ cell3009.check = true :=
  Or.inl (by decide +kernel)

def cell3010 : QuadraticCell :=
  ⟨24, ![0, 14, 15, 18, 18], ![12, 348, 372, 444, 444], 13089970/10^8, 336374485/10^8⟩
theorem cell3010_ok : cell3010.linearCheck = true ∨ cell3010.check = true :=
  Or.inl (by decide +kernel)

def cell3011 : QuadraticCell :=
  ⟨24, ![0, 14, 15, 18, 19], ![12, 348, 372, 444, 468], 13089970/10^8, 337224082/10^8⟩
theorem cell3011_ok : cell3011.linearCheck = true ∨ cell3011.check = true :=
  Or.inl (by decide +kernel)

def cell3012 : QuadraticCell :=
  ⟨24, ![0, 14, 15, 18, 20], ![12, 348, 372, 444, 492], 13089970/10^8, 333267538/10^8⟩
theorem cell3012_ok : cell3012.linearCheck = true ∨ cell3012.check = true :=
  Or.inl (by decide +kernel)

def cell3013 : QuadraticCell :=
  ⟨24, ![0, 14, 15, 18, 21], ![12, 348, 372, 444, 516], 13089970/10^8, 324607596/10^8⟩
theorem cell3013_ok : cell3013.linearCheck = true ∨ cell3013.check = true :=
  Or.inl (by decide +kernel)

def cell3014 : QuadraticCell :=
  ⟨24, ![0, 14, 15, 19, 19], ![12, 348, 372, 468, 468], 13089970/10^8, 340081366/10^8⟩
theorem cell3014_ok : cell3014.linearCheck = true ∨ cell3014.check = true :=
  Or.inl (by decide +kernel)

def cell3015 : QuadraticCell :=
  ⟨24, ![0, 14, 15, 19, 20], ![12, 348, 372, 468, 492], 13089970/10^8, 338110975/10^8⟩
theorem cell3015_ok : cell3015.linearCheck = true ∨ cell3015.check = true :=
  Or.inl (by decide +kernel)

def cell3016 : QuadraticCell :=
  ⟨24, ![0, 14, 15, 19, 21], ![12, 348, 372, 468, 516], 13089970/10^8, 331364203/10^8⟩
theorem cell3016_ok : cell3016.linearCheck = true ∨ cell3016.check = true :=
  Or.inl (by decide +kernel)

def cell3017 : QuadraticCell :=
  ⟨24, ![0, 14, 15, 20, 20], ![12, 348, 372, 492, 492], 13089970/10^8, 338150402/10^8⟩
theorem cell3017_ok : cell3017.linearCheck = true ∨ cell3017.check = true :=
  Or.inl (by decide +kernel)

def cell3018 : QuadraticCell :=
  ⟨24, ![0, 14, 15, 20, 21], ![12, 348, 372, 492, 516], 13089970/10^8, 333384797/10^8⟩
theorem cell3018_ok : cell3018.linearCheck = true ∨ cell3018.check = true :=
  Or.inl (by decide +kernel)

def cell3019 : QuadraticCell :=
  ⟨24, ![0, 14, 15, 20, 22], ![12, 348, 372, 492, 540], 13089970/10^8, 323938745/10^8⟩
theorem cell3019_ok : cell3019.linearCheck = true ∨ cell3019.check = true :=
  Or.inl (by decide +kernel)

def cell3020 : QuadraticCell :=
  ⟨24, ![0, 14, 15, 21, 21], ![12, 348, 372, 516, 516], 13089970/10^8, 330617783/10^8⟩
theorem cell3020_ok : cell3020.linearCheck = true ∨ cell3020.check = true :=
  Or.inl (by decide +kernel)

def cell3021 : QuadraticCell :=
  ⟨24, ![0, 14, 15, 21, 22], ![12, 348, 372, 516, 540], 13089970/10^8, 323133921/10^8⟩
theorem cell3021_ok : cell3021.linearCheck = true ∨ cell3021.check = true :=
  Or.inl (by decide +kernel)

def cell3022 : QuadraticCell :=
  ⟨24, ![0, 14, 15, 22, 22], ![12, 348, 372, 540, 540], 13089970/10^8, 317625424/10^8⟩
theorem cell3022_ok : cell3022.linearCheck = true ∨ cell3022.check = true :=
  Or.inl (by decide +kernel)

def cell3023 : QuadraticCell :=
  ⟨24, ![0, 14, 16, 16, 16], ![12, 348, 396, 396, 396], 13089970/10^8, 325025908/10^8⟩
theorem cell3023_ok : cell3023.linearCheck = true ∨ cell3023.check = true :=
  Or.inl (by decide +kernel)

def cell3024 : QuadraticCell :=
  ⟨24, ![0, 14, 16, 16, 17], ![12, 348, 396, 396, 420], 13089970/10^8, 333117495/10^8⟩
theorem cell3024_ok : cell3024.linearCheck = true ∨ cell3024.check = true :=
  Or.inl (by decide +kernel)

def cell3025 : QuadraticCell :=
  ⟨24, ![0, 14, 16, 16, 18], ![12, 348, 396, 396, 444], 13089970/10^8, 336491517/10^8⟩
theorem cell3025_ok : cell3025.linearCheck = true ∨ cell3025.check = true :=
  Or.inl (by decide +kernel)

def cell3026 : QuadraticCell :=
  ⟨24, ![0, 14, 16, 16, 19], ![12, 348, 396, 396, 468], 13089970/10^8, 335060745/10^8⟩
theorem cell3026_ok : cell3026.linearCheck = true ∨ cell3026.check = true :=
  Or.inl (by decide +kernel)

def cell3027 : QuadraticCell :=
  ⟨24, ![0, 14, 16, 17, 17], ![12, 348, 396, 420, 420], 13089970/10^8, 343009704/10^8⟩
theorem cell3027_ok : cell3027.linearCheck = true ∨ cell3027.check = true :=
  Or.inl (by decide +kernel)

def cell3028 : QuadraticCell :=
  ⟨24, ![0, 14, 16, 17, 18], ![12, 348, 396, 420, 444], 13089970/10^8, 348183081/10^8⟩
theorem cell3028_ok : cell3028.linearCheck = true ∨ cell3028.check = true :=
  Or.inl (by decide +kernel)

def cell3029 : QuadraticCell :=
  ⟨24, ![0, 14, 16, 17, 19], ![12, 348, 396, 420, 468], 13089970/10^8, 348498183/10^8⟩
theorem cell3029_ok : cell3029.linearCheck = true ∨ cell3029.check = true :=
  Or.inl (by decide +kernel)

def cell3030 : QuadraticCell :=
  ⟨24, ![0, 14, 16, 18, 18], ![12, 348, 396, 444, 444], 13089970/10^8, 355204484/10^8⟩
theorem cell3030_ok : cell3030.linearCheck = true ∨ cell3030.check = true :=
  Or.inl (by decide +kernel)

def cell3031 : QuadraticCell :=
  ⟨24, ![0, 14, 16, 18, 19], ![12, 348, 396, 444, 468], 13089970/10^8, 357360149/10^8⟩
theorem cell3031_ok : cell3031.linearCheck = true ∨ cell3031.check = true :=
  Or.inl (by decide +kernel)

def cell3032 : QuadraticCell :=
  ⟨24, ![0, 14, 16, 18, 20], ![12, 348, 396, 444, 492], 13089970/10^8, 354591216/10^8⟩
theorem cell3032_ok : cell3032.linearCheck = true ∨ cell3032.check = true :=
  Or.inl (by decide +kernel)

def cell3033 : QuadraticCell :=
  ⟨24, ![0, 14, 16, 18, 21], ![12, 348, 396, 444, 516], 13089970/10^8, 346973388/10^8⟩
theorem cell3033_ok : cell3033.linearCheck = true ∨ cell3033.check = true :=
  Or.inl (by decide +kernel)

def cell3034 : QuadraticCell :=
  ⟨24, ![0, 14, 16, 19, 19], ![12, 348, 396, 468, 468], 13089970/10^8, 361393544/10^8⟩
theorem cell3034_ok : cell3034.linearCheck = true ∨ cell3034.check = true :=
  Or.inl (by decide +kernel)

def cell3035 : QuadraticCell :=
  ⟨24, ![0, 14, 16, 19, 20], ![12, 348, 396, 468, 492], 13089970/10^8, 360486440/10^8⟩
theorem cell3035_ok : cell3035.linearCheck = true ∨ cell3035.check = true :=
  Or.inl (by decide +kernel)

def cell3036 : QuadraticCell :=
  ⟨24, ![0, 14, 16, 19, 21], ![12, 348, 396, 468, 516], 13089970/10^8, 354663839/10^8⟩
theorem cell3036_ok : cell3036.linearCheck = true ∨ cell3036.check = true :=
  Or.inl (by decide +kernel)

def cell3037 : QuadraticCell :=
  ⟨24, ![0, 14, 16, 20, 20], ![12, 348, 396, 492, 492], 13089970/10^8, 361467314/10^8⟩
theorem cell3037_ok : cell3037.linearCheck = true ∨ cell3037.check = true :=
  Or.inl (by decide +kernel)

def cell3038 : QuadraticCell :=
  ⟨24, ![0, 14, 16, 20, 21], ![12, 348, 396, 492, 516], 13089970/10^8, 357506797/10^8⟩
theorem cell3038_ok : cell3038.linearCheck = true ∨ cell3038.check = true :=
  Or.inl (by decide +kernel)

def cell3039 : QuadraticCell :=
  ⟨24, ![0, 14, 16, 20, 22], ![12, 348, 396, 492, 540], 13089970/10^8, 348714779/10^8⟩
theorem cell3039_ok : cell3039.linearCheck = true ∨ cell3039.check = true :=
  Or.inl (by decide +kernel)

def cell3040 : QuadraticCell :=
  ⟨24, ![0, 14, 16, 21, 21], ![12, 348, 396, 516, 516], 13089970/10^8, 355424489/10^8⟩
theorem cell3040_ok : cell3040.linearCheck = true ∨ cell3040.check = true :=
  Or.inl (by decide +kernel)

def cell3041 : QuadraticCell :=
  ⟨24, ![0, 14, 16, 21, 22], ![12, 348, 396, 516, 540], 13089970/10^8, 348473786/10^8⟩
theorem cell3041_ok : cell3041.linearCheck = true ∨ cell3041.check = true :=
  Or.inl (by decide +kernel)

def cell3042 : QuadraticCell :=
  ⟨24, ![0, 14, 16, 22, 22], ![12, 348, 396, 540, 540], 13089970/10^8, 343372042/10^8⟩
theorem cell3042_ok : cell3042.linearCheck = true ∨ cell3042.check = true :=
  Or.inl (by decide +kernel)

def cell3043 : QuadraticCell :=
  ⟨24, ![0, 14, 17, 17, 17], ![12, 348, 420, 420, 420], 13089970/10^8, 354551851/10^8⟩
theorem cell3043_ok : cell3043.linearCheck = true ∨ cell3043.check = true :=
  Or.inl (by decide +kernel)

def cell3044 : QuadraticCell :=
  ⟨24, ![0, 14, 17, 17, 18], ![12, 348, 420, 420, 444], 13089970/10^8, 361385309/10^8⟩
theorem cell3044_ok : cell3044.linearCheck = true ∨ cell3044.check = true :=
  Or.inl (by decide +kernel)

def cell3045 : QuadraticCell :=
  ⟨24, ![0, 14, 17, 17, 19], ![12, 348, 420, 420, 468], 13089970/10^8, 363316984/10^8⟩
theorem cell3045_ok : cell3045.linearCheck = true ∨ cell3045.check = true :=
  Or.inl (by decide +kernel)

def cell3046 : QuadraticCell :=
  ⟨24, ![0, 14, 17, 18, 18], ![12, 348, 420, 444, 444], 13089970/10^8, 369938690/10^8⟩
theorem cell3046_ok : cell3046.linearCheck = true ∨ cell3046.check = true :=
  Or.inl (by decide +kernel)

def cell3047 : QuadraticCell :=
  ⟨24, ![0, 14, 17, 18, 19], ![12, 348, 420, 444, 468], 13089970/10^8, 373592089/10^8⟩
theorem cell3047_ok : cell3047.linearCheck = true ∨ cell3047.check = true :=
  Or.inl (by decide +kernel)

def cell3048 : QuadraticCell :=
  ⟨24, ![0, 14, 17, 18, 20], ![12, 348, 420, 444, 492], 13089970/10^8, 372241140/10^8⟩
theorem cell3048_ok : cell3048.linearCheck = true ∨ cell3048.check = true :=
  Or.inl (by decide +kernel)

def cell3049 : QuadraticCell :=
  ⟨24, ![0, 14, 17, 18, 21], ![12, 348, 420, 444, 516], 13089970/10^8, 365924242/10^8⟩
theorem cell3049_ok : cell3049.linearCheck = true ∨ cell3049.check = true :=
  Or.inl (by decide +kernel)

def cell3050 : QuadraticCell :=
  ⟨24, ![0, 14, 17, 19, 19], ![12, 348, 420, 468, 468], 13089970/10^8, 379012441/10^8⟩
theorem cell3050_ok : cell3050.linearCheck = true ∨ cell3050.check = true :=
  Or.inl (by decide +kernel)

def cell3051 : QuadraticCell :=
  ⟨24, ![0, 14, 17, 19, 20], ![12, 348, 420, 468, 492], 13089970/10^8, 379419784/10^8⟩
theorem cell3051_ok : cell3051.linearCheck = true ∨ cell3051.check = true :=
  Or.inl (by decide +kernel)

def cell3052 : QuadraticCell :=
  ⟨24, ![0, 14, 17, 19, 21], ![12, 348, 420, 468, 516], 13089970/10^8, 374802377/10^8⟩
theorem cell3052_ok : cell3052.linearCheck = true ∨ cell3052.check = true :=
  Or.inl (by decide +kernel)

def cell3053 : QuadraticCell :=
  ⟨24, ![0, 14, 17, 20, 20], ![12, 348, 420, 492, 492], 13089970/10^8, 381616669/10^8⟩
theorem cell3053_ok : cell3053.linearCheck = true ∨ cell3053.check = true :=
  Or.inl (by decide +kernel)

def cell3054 : QuadraticCell :=
  ⟨24, ![0, 14, 17, 20, 21], ![12, 348, 420, 492, 516], 13089970/10^8, 378768077/10^8⟩
theorem cell3054_ok : cell3054.linearCheck = true ∨ cell3054.check = true :=
  Or.inl (by decide +kernel)

def cell3055 : QuadraticCell :=
  ⟨24, ![0, 14, 17, 20, 22], ![12, 348, 420, 492, 540], 13089970/10^8, 370956743/10^8⟩
theorem cell3055_ok : cell3055.linearCheck = true ∨ cell3055.check = true :=
  Or.inl (by decide +kernel)

def cell3056 : QuadraticCell :=
  ⟨24, ![0, 14, 17, 21, 21], ![12, 348, 420, 516, 516], 13089970/10^8, 377706496/10^8⟩
theorem cell3056_ok : cell3056.linearCheck = true ∨ cell3056.check = true :=
  Or.inl (by decide +kernel)

def cell3057 : QuadraticCell :=
  ⟨24, ![0, 14, 17, 21, 22], ![12, 348, 420, 516, 540], 13089970/10^8, 371648182/10^8⟩
theorem cell3057_ok : cell3057.linearCheck = true ∨ cell3057.check = true :=
  Or.inl (by decide +kernel)

def cell3058 : QuadraticCell :=
  ⟨24, ![0, 14, 17, 22, 22], ![12, 348, 420, 540, 540], 13089970/10^8, 367349306/10^8⟩
theorem cell3058_ok : cell3058.linearCheck = true ∨ cell3058.check = true :=
  Or.inl (by decide +kernel)

def cell3059 : QuadraticCell :=
  ⟨24, ![0, 15, 15, 15, 16], ![12, 372, 372, 372, 396], 13089970/10^8, 318085972/10^8⟩
theorem cell3059_ok : cell3059.linearCheck = true ∨ cell3059.check = true :=
  Or.inl (by decide +kernel)

def cell3060 : QuadraticCell :=
  ⟨24, ![0, 15, 15, 15, 17], ![12, 372, 372, 372, 420], 13089970/10^8, 324116375/10^8⟩
theorem cell3060_ok : cell3060.linearCheck = true ∨ cell3060.check = true :=
  Or.inl (by decide +kernel)

def cell3061 : QuadraticCell :=
  ⟨24, ![0, 15, 15, 16, 16], ![12, 372, 372, 396, 396], 13089970/10^8, 330395063/10^8⟩
theorem cell3061_ok : cell3061.linearCheck = true ∨ cell3061.check = true :=
  Or.inl (by decide +kernel)

def cell3062 : QuadraticCell :=
  ⟨24, ![0, 15, 15, 16, 17], ![12, 372, 372, 396, 420], 13089970/10^8, 338157007/10^8⟩
theorem cell3062_ok : cell3062.linearCheck = true ∨ cell3062.check = true :=
  Or.inl (by decide +kernel)

def cell3063 : QuadraticCell :=
  ⟨24, ![0, 15, 15, 16, 18], ![12, 372, 372, 396, 444], 13089970/10^8, 341163944/10^8⟩
theorem cell3063_ok : cell3063.linearCheck = true ∨ cell3063.check = true :=
  Or.inl (by decide +kernel)

def cell3064 : QuadraticCell :=
  ⟨24, ![0, 15, 15, 16, 19], ![12, 372, 372, 396, 468], 13089970/10^8, 339337175/10^8⟩
theorem cell3064_ok : cell3064.linearCheck = true ∨ cell3064.check = true :=
  Or.inl (by decide +kernel)

def cell3065 : QuadraticCell :=
  ⟨24, ![0, 15, 15, 17, 17], ![12, 372, 372, 420, 420], 13089970/10^8, 347710213/10^8⟩
theorem cell3065_ok : cell3065.linearCheck = true ∨ cell3065.check = true :=
  Or.inl (by decide +kernel)

def cell3066 : QuadraticCell :=
  ⟨24, ![0, 15, 15, 17, 18], ![12, 372, 372, 420, 444], 13089970/10^8, 352507577/10^8⟩
theorem cell3066_ok : cell3066.linearCheck = true ∨ cell3066.check = true :=
  Or.inl (by decide +kernel)

def cell3067 : QuadraticCell :=
  ⟨24, ![0, 15, 15, 17, 19], ![12, 372, 372, 420, 468], 13089970/10^8, 352418555/10^8⟩
theorem cell3067_ok : cell3067.linearCheck = true ∨ cell3067.check = true :=
  Or.inl (by decide +kernel)

def cell3068 : QuadraticCell :=
  ⟨24, ![0, 15, 15, 18, 18], ![12, 372, 372, 444, 444], 13089970/10^8, 359143090/10^8⟩
theorem cell3068_ok : cell3068.linearCheck = true ∨ cell3068.check = true :=
  Or.inl (by decide +kernel)

def cell3069 : QuadraticCell :=
  ⟨24, ![0, 15, 15, 18, 19], ![12, 372, 372, 444, 468], 13089970/10^8, 360884372/10^8⟩
theorem cell3069_ok : cell3069.linearCheck = true ∨ cell3069.check = true :=
  Or.inl (by decide +kernel)

def cell3070 : QuadraticCell :=
  ⟨24, ![0, 15, 15, 18, 20], ![12, 372, 372, 444, 492], 13089970/10^8, 357683467/10^8⟩
theorem cell3070_ok : cell3070.linearCheck = true ∨ cell3070.check = true :=
  Or.inl (by decide +kernel)

def cell3071 : QuadraticCell :=
  ⟨24, ![0, 15, 15, 18, 21], ![12, 372, 372, 444, 516], 13089970/10^8, 349628806/10^8⟩
theorem cell3071_ok : cell3071.linearCheck = true ∨ cell3071.check = true :=
  Or.inl (by decide +kernel)

def part0 : List QuadraticCell := [cell2688, cell2689, cell2690, cell2691, cell2692, cell2693, cell2694, cell2695, cell2696, cell2697, cell2698, cell2699]
theorem part0_ok (c : QuadraticCell) (h : c ∈ part0) : c.linearCheck = true ∨ c.check = true := by
  simp only [part0, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell2688_ok
  · exact cell2689_ok
  · exact cell2690_ok
  · exact cell2691_ok
  · exact cell2692_ok
  · exact cell2693_ok
  · exact cell2694_ok
  · exact cell2695_ok
  · exact cell2696_ok
  · exact cell2697_ok
  · exact cell2698_ok
  · exact cell2699_ok

def part1 : List QuadraticCell := [cell2700, cell2701, cell2702, cell2703, cell2704, cell2705, cell2706, cell2707, cell2708, cell2709, cell2710, cell2711]
theorem part1_ok (c : QuadraticCell) (h : c ∈ part1) : c.linearCheck = true ∨ c.check = true := by
  simp only [part1, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell2700_ok
  · exact cell2701_ok
  · exact cell2702_ok
  · exact cell2703_ok
  · exact cell2704_ok
  · exact cell2705_ok
  · exact cell2706_ok
  · exact cell2707_ok
  · exact cell2708_ok
  · exact cell2709_ok
  · exact cell2710_ok
  · exact cell2711_ok

def part2 : List QuadraticCell := [cell2712, cell2713, cell2714, cell2715, cell2716, cell2717, cell2718, cell2719, cell2720, cell2721, cell2722, cell2723]
theorem part2_ok (c : QuadraticCell) (h : c ∈ part2) : c.linearCheck = true ∨ c.check = true := by
  simp only [part2, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell2712_ok
  · exact cell2713_ok
  · exact cell2714_ok
  · exact cell2715_ok
  · exact cell2716_ok
  · exact cell2717_ok
  · exact cell2718_ok
  · exact cell2719_ok
  · exact cell2720_ok
  · exact cell2721_ok
  · exact cell2722_ok
  · exact cell2723_ok

def part3 : List QuadraticCell := [cell2724, cell2725, cell2726, cell2727, cell2728, cell2729, cell2730, cell2731, cell2732, cell2733, cell2734, cell2735]
theorem part3_ok (c : QuadraticCell) (h : c ∈ part3) : c.linearCheck = true ∨ c.check = true := by
  simp only [part3, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell2724_ok
  · exact cell2725_ok
  · exact cell2726_ok
  · exact cell2727_ok
  · exact cell2728_ok
  · exact cell2729_ok
  · exact cell2730_ok
  · exact cell2731_ok
  · exact cell2732_ok
  · exact cell2733_ok
  · exact cell2734_ok
  · exact cell2735_ok

def part4 : List QuadraticCell := [cell2736, cell2737, cell2738, cell2739, cell2740, cell2741, cell2742, cell2743, cell2744, cell2745, cell2746, cell2747]
theorem part4_ok (c : QuadraticCell) (h : c ∈ part4) : c.linearCheck = true ∨ c.check = true := by
  simp only [part4, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell2736_ok
  · exact cell2737_ok
  · exact cell2738_ok
  · exact cell2739_ok
  · exact cell2740_ok
  · exact cell2741_ok
  · exact cell2742_ok
  · exact cell2743_ok
  · exact cell2744_ok
  · exact cell2745_ok
  · exact cell2746_ok
  · exact cell2747_ok

def part5 : List QuadraticCell := [cell2748, cell2749, cell2750, cell2751, cell2752, cell2753, cell2754, cell2755, cell2756, cell2757, cell2758, cell2759]
theorem part5_ok (c : QuadraticCell) (h : c ∈ part5) : c.linearCheck = true ∨ c.check = true := by
  simp only [part5, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell2748_ok
  · exact cell2749_ok
  · exact cell2750_ok
  · exact cell2751_ok
  · exact cell2752_ok
  · exact cell2753_ok
  · exact cell2754_ok
  · exact cell2755_ok
  · exact cell2756_ok
  · exact cell2757_ok
  · exact cell2758_ok
  · exact cell2759_ok

def part6 : List QuadraticCell := [cell2760, cell2761, cell2762, cell2763, cell2764, cell2765, cell2766, cell2767, cell2768, cell2769, cell2770, cell2771]
theorem part6_ok (c : QuadraticCell) (h : c ∈ part6) : c.linearCheck = true ∨ c.check = true := by
  simp only [part6, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell2760_ok
  · exact cell2761_ok
  · exact cell2762_ok
  · exact cell2763_ok
  · exact cell2764_ok
  · exact cell2765_ok
  · exact cell2766_ok
  · exact cell2767_ok
  · exact cell2768_ok
  · exact cell2769_ok
  · exact cell2770_ok
  · exact cell2771_ok

def part7 : List QuadraticCell := [cell2772, cell2773, cell2774, cell2775, cell2776, cell2777, cell2778, cell2779, cell2780, cell2781, cell2782, cell2783]
theorem part7_ok (c : QuadraticCell) (h : c ∈ part7) : c.linearCheck = true ∨ c.check = true := by
  simp only [part7, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell2772_ok
  · exact cell2773_ok
  · exact cell2774_ok
  · exact cell2775_ok
  · exact cell2776_ok
  · exact cell2777_ok
  · exact cell2778_ok
  · exact cell2779_ok
  · exact cell2780_ok
  · exact cell2781_ok
  · exact cell2782_ok
  · exact cell2783_ok

def part8 : List QuadraticCell := [cell2784, cell2785, cell2786, cell2787, cell2788, cell2789, cell2790, cell2791, cell2792, cell2793, cell2794, cell2795]
theorem part8_ok (c : QuadraticCell) (h : c ∈ part8) : c.linearCheck = true ∨ c.check = true := by
  simp only [part8, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell2784_ok
  · exact cell2785_ok
  · exact cell2786_ok
  · exact cell2787_ok
  · exact cell2788_ok
  · exact cell2789_ok
  · exact cell2790_ok
  · exact cell2791_ok
  · exact cell2792_ok
  · exact cell2793_ok
  · exact cell2794_ok
  · exact cell2795_ok

def part9 : List QuadraticCell := [cell2796, cell2797, cell2798, cell2799, cell2800, cell2801, cell2802, cell2803, cell2804, cell2805, cell2806, cell2807]
theorem part9_ok (c : QuadraticCell) (h : c ∈ part9) : c.linearCheck = true ∨ c.check = true := by
  simp only [part9, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell2796_ok
  · exact cell2797_ok
  · exact cell2798_ok
  · exact cell2799_ok
  · exact cell2800_ok
  · exact cell2801_ok
  · exact cell2802_ok
  · exact cell2803_ok
  · exact cell2804_ok
  · exact cell2805_ok
  · exact cell2806_ok
  · exact cell2807_ok

def part10 : List QuadraticCell := [cell2808, cell2809, cell2810, cell2811, cell2812, cell2813, cell2814, cell2815, cell2816, cell2817, cell2818, cell2819]
theorem part10_ok (c : QuadraticCell) (h : c ∈ part10) : c.linearCheck = true ∨ c.check = true := by
  simp only [part10, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell2808_ok
  · exact cell2809_ok
  · exact cell2810_ok
  · exact cell2811_ok
  · exact cell2812_ok
  · exact cell2813_ok
  · exact cell2814_ok
  · exact cell2815_ok
  · exact cell2816_ok
  · exact cell2817_ok
  · exact cell2818_ok
  · exact cell2819_ok

def part11 : List QuadraticCell := [cell2820, cell2821, cell2822, cell2823, cell2824, cell2825, cell2826, cell2827, cell2828, cell2829, cell2830, cell2831]
theorem part11_ok (c : QuadraticCell) (h : c ∈ part11) : c.linearCheck = true ∨ c.check = true := by
  simp only [part11, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell2820_ok
  · exact cell2821_ok
  · exact cell2822_ok
  · exact cell2823_ok
  · exact cell2824_ok
  · exact cell2825_ok
  · exact cell2826_ok
  · exact cell2827_ok
  · exact cell2828_ok
  · exact cell2829_ok
  · exact cell2830_ok
  · exact cell2831_ok

def part12 : List QuadraticCell := [cell2832, cell2833, cell2834, cell2835, cell2836, cell2837, cell2838, cell2839, cell2840, cell2841, cell2842, cell2843]
theorem part12_ok (c : QuadraticCell) (h : c ∈ part12) : c.linearCheck = true ∨ c.check = true := by
  simp only [part12, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell2832_ok
  · exact cell2833_ok
  · exact cell2834_ok
  · exact cell2835_ok
  · exact cell2836_ok
  · exact cell2837_ok
  · exact cell2838_ok
  · exact cell2839_ok
  · exact cell2840_ok
  · exact cell2841_ok
  · exact cell2842_ok
  · exact cell2843_ok

def part13 : List QuadraticCell := [cell2844, cell2845, cell2846, cell2847, cell2848, cell2849, cell2850, cell2851, cell2852, cell2853, cell2854, cell2855]
theorem part13_ok (c : QuadraticCell) (h : c ∈ part13) : c.linearCheck = true ∨ c.check = true := by
  simp only [part13, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell2844_ok
  · exact cell2845_ok
  · exact cell2846_ok
  · exact cell2847_ok
  · exact cell2848_ok
  · exact cell2849_ok
  · exact cell2850_ok
  · exact cell2851_ok
  · exact cell2852_ok
  · exact cell2853_ok
  · exact cell2854_ok
  · exact cell2855_ok

def part14 : List QuadraticCell := [cell2856, cell2857, cell2858, cell2859, cell2860, cell2861, cell2862, cell2863, cell2864, cell2865, cell2866, cell2867]
theorem part14_ok (c : QuadraticCell) (h : c ∈ part14) : c.linearCheck = true ∨ c.check = true := by
  simp only [part14, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell2856_ok
  · exact cell2857_ok
  · exact cell2858_ok
  · exact cell2859_ok
  · exact cell2860_ok
  · exact cell2861_ok
  · exact cell2862_ok
  · exact cell2863_ok
  · exact cell2864_ok
  · exact cell2865_ok
  · exact cell2866_ok
  · exact cell2867_ok

def part15 : List QuadraticCell := [cell2868, cell2869, cell2870, cell2871, cell2872, cell2873, cell2874, cell2875, cell2876, cell2877, cell2878, cell2879]
theorem part15_ok (c : QuadraticCell) (h : c ∈ part15) : c.linearCheck = true ∨ c.check = true := by
  simp only [part15, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell2868_ok
  · exact cell2869_ok
  · exact cell2870_ok
  · exact cell2871_ok
  · exact cell2872_ok
  · exact cell2873_ok
  · exact cell2874_ok
  · exact cell2875_ok
  · exact cell2876_ok
  · exact cell2877_ok
  · exact cell2878_ok
  · exact cell2879_ok

def part16 : List QuadraticCell := [cell2880, cell2881, cell2882, cell2883, cell2884, cell2885, cell2886, cell2887, cell2888, cell2889, cell2890, cell2891]
theorem part16_ok (c : QuadraticCell) (h : c ∈ part16) : c.linearCheck = true ∨ c.check = true := by
  simp only [part16, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell2880_ok
  · exact cell2881_ok
  · exact cell2882_ok
  · exact cell2883_ok
  · exact cell2884_ok
  · exact cell2885_ok
  · exact cell2886_ok
  · exact cell2887_ok
  · exact cell2888_ok
  · exact cell2889_ok
  · exact cell2890_ok
  · exact cell2891_ok

def part17 : List QuadraticCell := [cell2892, cell2893, cell2894, cell2895, cell2896, cell2897, cell2898, cell2899, cell2900, cell2901, cell2902, cell2903]
theorem part17_ok (c : QuadraticCell) (h : c ∈ part17) : c.linearCheck = true ∨ c.check = true := by
  simp only [part17, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell2892_ok
  · exact cell2893_ok
  · exact cell2894_ok
  · exact cell2895_ok
  · exact cell2896_ok
  · exact cell2897_ok
  · exact cell2898_ok
  · exact cell2899_ok
  · exact cell2900_ok
  · exact cell2901_ok
  · exact cell2902_ok
  · exact cell2903_ok

def part18 : List QuadraticCell := [cell2904, cell2905, cell2906, cell2907, cell2908, cell2909, cell2910, cell2911, cell2912, cell2913, cell2914, cell2915]
theorem part18_ok (c : QuadraticCell) (h : c ∈ part18) : c.linearCheck = true ∨ c.check = true := by
  simp only [part18, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell2904_ok
  · exact cell2905_ok
  · exact cell2906_ok
  · exact cell2907_ok
  · exact cell2908_ok
  · exact cell2909_ok
  · exact cell2910_ok
  · exact cell2911_ok
  · exact cell2912_ok
  · exact cell2913_ok
  · exact cell2914_ok
  · exact cell2915_ok

def part19 : List QuadraticCell := [cell2916, cell2917, cell2918, cell2919, cell2920, cell2921, cell2922, cell2923, cell2924, cell2925, cell2926, cell2927]
theorem part19_ok (c : QuadraticCell) (h : c ∈ part19) : c.linearCheck = true ∨ c.check = true := by
  simp only [part19, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell2916_ok
  · exact cell2917_ok
  · exact cell2918_ok
  · exact cell2919_ok
  · exact cell2920_ok
  · exact cell2921_ok
  · exact cell2922_ok
  · exact cell2923_ok
  · exact cell2924_ok
  · exact cell2925_ok
  · exact cell2926_ok
  · exact cell2927_ok

def part20 : List QuadraticCell := [cell2928, cell2929, cell2930, cell2931, cell2932, cell2933, cell2934, cell2935, cell2936, cell2937, cell2938, cell2939]
theorem part20_ok (c : QuadraticCell) (h : c ∈ part20) : c.linearCheck = true ∨ c.check = true := by
  simp only [part20, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell2928_ok
  · exact cell2929_ok
  · exact cell2930_ok
  · exact cell2931_ok
  · exact cell2932_ok
  · exact cell2933_ok
  · exact cell2934_ok
  · exact cell2935_ok
  · exact cell2936_ok
  · exact cell2937_ok
  · exact cell2938_ok
  · exact cell2939_ok

def part21 : List QuadraticCell := [cell2940, cell2941, cell2942, cell2943, cell2944, cell2945, cell2946, cell2947, cell2948, cell2949, cell2950, cell2951]
theorem part21_ok (c : QuadraticCell) (h : c ∈ part21) : c.linearCheck = true ∨ c.check = true := by
  simp only [part21, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell2940_ok
  · exact cell2941_ok
  · exact cell2942_ok
  · exact cell2943_ok
  · exact cell2944_ok
  · exact cell2945_ok
  · exact cell2946_ok
  · exact cell2947_ok
  · exact cell2948_ok
  · exact cell2949_ok
  · exact cell2950_ok
  · exact cell2951_ok

def part22 : List QuadraticCell := [cell2952, cell2953, cell2954, cell2955, cell2956, cell2957, cell2958, cell2959, cell2960, cell2961, cell2962, cell2963]
theorem part22_ok (c : QuadraticCell) (h : c ∈ part22) : c.linearCheck = true ∨ c.check = true := by
  simp only [part22, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell2952_ok
  · exact cell2953_ok
  · exact cell2954_ok
  · exact cell2955_ok
  · exact cell2956_ok
  · exact cell2957_ok
  · exact cell2958_ok
  · exact cell2959_ok
  · exact cell2960_ok
  · exact cell2961_ok
  · exact cell2962_ok
  · exact cell2963_ok

def part23 : List QuadraticCell := [cell2964, cell2965, cell2966, cell2967, cell2968, cell2969, cell2970, cell2971, cell2972, cell2973, cell2974, cell2975]
theorem part23_ok (c : QuadraticCell) (h : c ∈ part23) : c.linearCheck = true ∨ c.check = true := by
  simp only [part23, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell2964_ok
  · exact cell2965_ok
  · exact cell2966_ok
  · exact cell2967_ok
  · exact cell2968_ok
  · exact cell2969_ok
  · exact cell2970_ok
  · exact cell2971_ok
  · exact cell2972_ok
  · exact cell2973_ok
  · exact cell2974_ok
  · exact cell2975_ok

def part24 : List QuadraticCell := [cell2976, cell2977, cell2978, cell2979, cell2980, cell2981, cell2982, cell2983, cell2984, cell2985, cell2986, cell2987]
theorem part24_ok (c : QuadraticCell) (h : c ∈ part24) : c.linearCheck = true ∨ c.check = true := by
  simp only [part24, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell2976_ok
  · exact cell2977_ok
  · exact cell2978_ok
  · exact cell2979_ok
  · exact cell2980_ok
  · exact cell2981_ok
  · exact cell2982_ok
  · exact cell2983_ok
  · exact cell2984_ok
  · exact cell2985_ok
  · exact cell2986_ok
  · exact cell2987_ok

def part25 : List QuadraticCell := [cell2988, cell2989, cell2990, cell2991, cell2992, cell2993, cell2994, cell2995, cell2996, cell2997, cell2998, cell2999]
theorem part25_ok (c : QuadraticCell) (h : c ∈ part25) : c.linearCheck = true ∨ c.check = true := by
  simp only [part25, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell2988_ok
  · exact cell2989_ok
  · exact cell2990_ok
  · exact cell2991_ok
  · exact cell2992_ok
  · exact cell2993_ok
  · exact cell2994_ok
  · exact cell2995_ok
  · exact cell2996_ok
  · exact cell2997_ok
  · exact cell2998_ok
  · exact cell2999_ok

def part26 : List QuadraticCell := [cell3000, cell3001, cell3002, cell3003, cell3004, cell3005, cell3006, cell3007, cell3008, cell3009, cell3010, cell3011]
theorem part26_ok (c : QuadraticCell) (h : c ∈ part26) : c.linearCheck = true ∨ c.check = true := by
  simp only [part26, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell3000_ok
  · exact cell3001_ok
  · exact cell3002_ok
  · exact cell3003_ok
  · exact cell3004_ok
  · exact cell3005_ok
  · exact cell3006_ok
  · exact cell3007_ok
  · exact cell3008_ok
  · exact cell3009_ok
  · exact cell3010_ok
  · exact cell3011_ok

def part27 : List QuadraticCell := [cell3012, cell3013, cell3014, cell3015, cell3016, cell3017, cell3018, cell3019, cell3020, cell3021, cell3022, cell3023]
theorem part27_ok (c : QuadraticCell) (h : c ∈ part27) : c.linearCheck = true ∨ c.check = true := by
  simp only [part27, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell3012_ok
  · exact cell3013_ok
  · exact cell3014_ok
  · exact cell3015_ok
  · exact cell3016_ok
  · exact cell3017_ok
  · exact cell3018_ok
  · exact cell3019_ok
  · exact cell3020_ok
  · exact cell3021_ok
  · exact cell3022_ok
  · exact cell3023_ok

def part28 : List QuadraticCell := [cell3024, cell3025, cell3026, cell3027, cell3028, cell3029, cell3030, cell3031, cell3032, cell3033, cell3034, cell3035]
theorem part28_ok (c : QuadraticCell) (h : c ∈ part28) : c.linearCheck = true ∨ c.check = true := by
  simp only [part28, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell3024_ok
  · exact cell3025_ok
  · exact cell3026_ok
  · exact cell3027_ok
  · exact cell3028_ok
  · exact cell3029_ok
  · exact cell3030_ok
  · exact cell3031_ok
  · exact cell3032_ok
  · exact cell3033_ok
  · exact cell3034_ok
  · exact cell3035_ok

def part29 : List QuadraticCell := [cell3036, cell3037, cell3038, cell3039, cell3040, cell3041, cell3042, cell3043, cell3044, cell3045, cell3046, cell3047]
theorem part29_ok (c : QuadraticCell) (h : c ∈ part29) : c.linearCheck = true ∨ c.check = true := by
  simp only [part29, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell3036_ok
  · exact cell3037_ok
  · exact cell3038_ok
  · exact cell3039_ok
  · exact cell3040_ok
  · exact cell3041_ok
  · exact cell3042_ok
  · exact cell3043_ok
  · exact cell3044_ok
  · exact cell3045_ok
  · exact cell3046_ok
  · exact cell3047_ok

def part30 : List QuadraticCell := [cell3048, cell3049, cell3050, cell3051, cell3052, cell3053, cell3054, cell3055, cell3056, cell3057, cell3058, cell3059]
theorem part30_ok (c : QuadraticCell) (h : c ∈ part30) : c.linearCheck = true ∨ c.check = true := by
  simp only [part30, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell3048_ok
  · exact cell3049_ok
  · exact cell3050_ok
  · exact cell3051_ok
  · exact cell3052_ok
  · exact cell3053_ok
  · exact cell3054_ok
  · exact cell3055_ok
  · exact cell3056_ok
  · exact cell3057_ok
  · exact cell3058_ok
  · exact cell3059_ok

def part31 : List QuadraticCell := [cell3060, cell3061, cell3062, cell3063, cell3064, cell3065, cell3066, cell3067, cell3068, cell3069, cell3070, cell3071]
theorem part31_ok (c : QuadraticCell) (h : c ∈ part31) : c.linearCheck = true ∨ c.check = true := by
  simp only [part31, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell3060_ok
  · exact cell3061_ok
  · exact cell3062_ok
  · exact cell3063_ok
  · exact cell3064_ok
  · exact cell3065_ok
  · exact cell3066_ok
  · exact cell3067_ok
  · exact cell3068_ok
  · exact cell3069_ok
  · exact cell3070_ok
  · exact cell3071_ok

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
end Profiles24_2688_3072
end QatlibOpenQuestions.MUB6.TaoPhaseGrid

#print axioms QatlibOpenQuestions.MUB6.TaoPhaseGrid.Profiles24_2688_3072.all_physical
