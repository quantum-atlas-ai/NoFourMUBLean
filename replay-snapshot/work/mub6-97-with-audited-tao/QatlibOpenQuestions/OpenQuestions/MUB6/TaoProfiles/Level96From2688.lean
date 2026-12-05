module

public import QatlibOpenQuestions.OpenQuestions.MUB6.TaoLinearCells
import Lean.Util.CollectAxioms

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace QatlibOpenQuestions.MUB6.TaoPhaseGrid
namespace Profiles96_2688_3072

def cell2688 : QuadraticCell :=
  ⟨96, ![1, 53, 54, 83, 84], ![9, 321, 327, 501, 507], 3272493/10^8, 260144017/10^8⟩
theorem cell2688_ok : cell2688.linearCheck = true ∨ cell2688.check = true :=
  Or.inr (by decide +kernel)

def cell2689 : QuadraticCell :=
  ⟨96, ![1, 53, 54, 83, 85], ![9, 321, 327, 501, 513], 3272493/10^8, 258879207/10^8⟩
theorem cell2689_ok : cell2689.linearCheck = true ∨ cell2689.check = true :=
  Or.inr (by decide +kernel)

def cell2690 : QuadraticCell :=
  ⟨96, ![1, 53, 54, 84, 84], ![9, 321, 327, 507, 507], 3272493/10^8, 259302660/10^8⟩
theorem cell2690_ok : cell2690.linearCheck = true ∨ cell2690.check = true :=
  Or.inr (by decide +kernel)

def cell2691 : QuadraticCell :=
  ⟨96, ![1, 53, 54, 84, 85], ![9, 321, 327, 507, 513], 3272493/10^8, 258199271/10^8⟩
theorem cell2691_ok : cell2691.linearCheck = true ∨ cell2691.check = true :=
  Or.inr (by decide +kernel)

def cell2692 : QuadraticCell :=
  ⟨96, ![1, 53, 54, 84, 86], ![9, 321, 327, 507, 519], 3272493/10^8, 256835233/10^8⟩
theorem cell2692_ok : cell2692.linearCheck = true ∨ cell2692.check = true :=
  Or.inr (by decide +kernel)

def cell2693 : QuadraticCell :=
  ⟨96, ![1, 53, 54, 85, 85], ![9, 321, 327, 513, 513], 3272493/10^8, 257257654/10^8⟩
theorem cell2693_ok : cell2693.linearCheck = true ∨ cell2693.check = true :=
  Or.inr (by decide +kernel)

def cell2694 : QuadraticCell :=
  ⟨96, ![1, 53, 54, 85, 86], ![9, 321, 327, 513, 519], 3272493/10^8, 256055528/10^8⟩
theorem cell2694_ok : cell2694.linearCheck = true ∨ cell2694.check = true :=
  Or.inr (by decide +kernel)

def cell2695 : QuadraticCell :=
  ⟨96, ![1, 53, 55, 62, 64], ![9, 321, 333, 375, 387], 3272493/10^8, 257421957/10^8⟩
theorem cell2695_ok : cell2695.linearCheck = true ∨ cell2695.check = true :=
  Or.inr (by decide +kernel)

def cell2696 : QuadraticCell :=
  ⟨96, ![1, 53, 55, 62, 65], ![9, 321, 333, 375, 393], 3272493/10^8, 258226809/10^8⟩
theorem cell2696_ok : cell2696.linearCheck = true ∨ cell2696.check = true :=
  Or.inr (by decide +kernel)

def cell2697 : QuadraticCell :=
  ⟨96, ![1, 53, 55, 63, 64], ![9, 321, 333, 381, 387], 3272493/10^8, 259065547/10^8⟩
theorem cell2697_ok : cell2697.linearCheck = true ∨ cell2697.check = true :=
  Or.inr (by decide +kernel)

def cell2698 : QuadraticCell :=
  ⟨96, ![1, 53, 55, 63, 65], ![9, 321, 333, 381, 393], 3272493/10^8, 260028632/10^8⟩
theorem cell2698_ok : cell2698.linearCheck = true ∨ cell2698.check = true :=
  Or.inr (by decide +kernel)

def cell2699 : QuadraticCell :=
  ⟨96, ![1, 53, 55, 64, 64], ![9, 321, 333, 387, 387], 3272493/10^8, 260448918/10^8⟩
theorem cell2699_ok : cell2699.linearCheck = true ∨ cell2699.check = true :=
  Or.inr (by decide +kernel)

def cell2700 : QuadraticCell :=
  ⟨96, ![1, 53, 55, 64, 65], ![9, 321, 333, 387, 393], 3272493/10^8, 261570316/10^8⟩
theorem cell2700_ok : cell2700.linearCheck = true ∨ cell2700.check = true :=
  Or.inl (by decide +kernel)

def cell2701 : QuadraticCell :=
  ⟨96, ![1, 53, 55, 64, 66], ![9, 321, 333, 387, 399], 3272493/10^8, 262428324/10^8⟩
theorem cell2701_ok : cell2701.linearCheck = true ∨ cell2701.check = true :=
  Or.inl (by decide +kernel)

def cell2702 : QuadraticCell :=
  ⟨96, ![1, 53, 55, 64, 67], ![9, 321, 333, 387, 405], 3272493/10^8, 263021858/10^8⟩
theorem cell2702_ok : cell2702.linearCheck = true ∨ cell2702.check = true :=
  Or.inl (by decide +kernel)

def cell2703 : QuadraticCell :=
  ⟨96, ![1, 53, 55, 65, 65], ![9, 321, 333, 393, 393], 3272493/10^8, 262849890/10^8⟩
theorem cell2703_ok : cell2703.linearCheck = true ∨ cell2703.check = true :=
  Or.inl (by decide +kernel)

def cell2704 : QuadraticCell :=
  ⟨96, ![1, 53, 55, 65, 66], ![9, 321, 333, 393, 399], 3272493/10^8, 263865722/10^8⟩
theorem cell2704_ok : cell2704.linearCheck = true ∨ cell2704.check = true :=
  Or.inl (by decide +kernel)

def cell2705 : QuadraticCell :=
  ⟨96, ![1, 53, 55, 65, 67], ![9, 321, 333, 393, 405], 3272493/10^8, 264616519/10^8⟩
theorem cell2705_ok : cell2705.linearCheck = true ∨ cell2705.check = true :=
  Or.inl (by decide +kernel)

def cell2706 : QuadraticCell :=
  ⟨96, ![1, 53, 55, 66, 66], ![9, 321, 333, 399, 399], 3272493/10^8, 265039275/10^8⟩
theorem cell2706_ok : cell2706.linearCheck = true ∨ cell2706.check = true :=
  Or.inl (by decide +kernel)

def cell2707 : QuadraticCell :=
  ⟨96, ![1, 53, 55, 66, 67], ![9, 321, 333, 399, 405], 3272493/10^8, 265947476/10^8⟩
theorem cell2707_ok : cell2707.linearCheck = true ∨ cell2707.check = true :=
  Or.inl (by decide +kernel)

def cell2708 : QuadraticCell :=
  ⟨96, ![1, 53, 55, 67, 67], ![9, 321, 333, 405, 405], 3272493/10^8, 267013007/10^8⟩
theorem cell2708_ok : cell2708.linearCheck = true ∨ cell2708.check = true :=
  Or.inl (by decide +kernel)

def cell2709 : QuadraticCell :=
  ⟨96, ![1, 53, 55, 82, 84], ![9, 321, 333, 495, 507], 3272493/10^8, 267183733/10^8⟩
theorem cell2709_ok : cell2709.linearCheck = true ∨ cell2709.check = true :=
  Or.inl (by decide +kernel)

def cell2710 : QuadraticCell :=
  ⟨96, ![1, 53, 55, 82, 85], ![9, 321, 333, 495, 513], 3272493/10^8, 265731062/10^8⟩
theorem cell2710_ok : cell2710.linearCheck = true ∨ cell2710.check = true :=
  Or.inl (by decide +kernel)

def cell2711 : QuadraticCell :=
  ⟨96, ![1, 53, 55, 83, 84], ![9, 321, 333, 501, 507], 3272493/10^8, 266577905/10^8⟩
theorem cell2711_ok : cell2711.linearCheck = true ∨ cell2711.check = true :=
  Or.inl (by decide +kernel)

def cell2712 : QuadraticCell :=
  ⟨96, ![1, 53, 55, 83, 85], ![9, 321, 333, 501, 513], 3272493/10^8, 265282000/10^8⟩
theorem cell2712_ok : cell2712.linearCheck = true ∨ cell2712.check = true :=
  Or.inl (by decide +kernel)

def cell2713 : QuadraticCell :=
  ⟨96, ![1, 53, 55, 84, 84], ![9, 321, 333, 507, 507], 3272493/10^8, 265705119/10^8⟩
theorem cell2713_ok : cell2713.linearCheck = true ∨ cell2713.check = true :=
  Or.inl (by decide +kernel)

def cell2714 : QuadraticCell :=
  ⟨96, ![1, 53, 55, 84, 85], ![9, 321, 333, 507, 513], 3272493/10^8, 264566495/10^8⟩
theorem cell2714_ok : cell2714.linearCheck = true ∨ cell2714.check = true :=
  Or.inl (by decide +kernel)

def cell2715 : QuadraticCell :=
  ⟨96, ![1, 53, 55, 84, 86], ![9, 321, 333, 507, 519], 3272493/10^8, 263163494/10^8⟩
theorem cell2715_ok : cell2715.linearCheck = true ∨ cell2715.check = true :=
  Or.inl (by decide +kernel)

def cell2716 : QuadraticCell :=
  ⟨96, ![1, 53, 55, 84, 87], ![9, 321, 333, 507, 525], 3272493/10^8, 261497922/10^8⟩
theorem cell2716_ok : cell2716.linearCheck = true ∨ cell2716.check = true :=
  Or.inl (by decide +kernel)

def cell2717 : QuadraticCell :=
  ⟨96, ![1, 53, 55, 85, 85], ![9, 321, 333, 513, 513], 3272493/10^8, 263585457/10^8⟩
theorem cell2717_ok : cell2717.linearCheck = true ∨ cell2717.check = true :=
  Or.inl (by decide +kernel)

def cell2718 : QuadraticCell :=
  ⟨96, ![1, 53, 55, 85, 86], ![9, 321, 333, 513, 519], 3272493/10^8, 262340136/10^8⟩
theorem cell2718_ok : cell2718.linearCheck = true ∨ cell2718.check = true :=
  Or.inl (by decide +kernel)

def cell2719 : QuadraticCell :=
  ⟨96, ![1, 53, 55, 85, 87], ![9, 321, 333, 513, 525], 3272493/10^8, 260832123/10^8⟩
theorem cell2719_ok : cell2719.linearCheck = true ∨ cell2719.check = true :=
  Or.inr (by decide +kernel)

def cell2720 : QuadraticCell :=
  ⟨96, ![1, 54, 54, 86, 86], ![9, 327, 327, 519, 519], 3272493/10^8, 261111847/10^8⟩
theorem cell2720_ok : cell2720.linearCheck = true ∨ cell2720.check = true :=
  Or.inr (by decide +kernel)

def cell2721 : QuadraticCell :=
  ⟨96, ![1, 54, 54, 86, 87], ![9, 327, 327, 519, 525], 3272493/10^8, 259752086/10^8⟩
theorem cell2721_ok : cell2721.linearCheck = true ∨ cell2721.check = true :=
  Or.inr (by decide +kernel)

def cell2722 : QuadraticCell :=
  ⟨96, ![1, 54, 54, 87, 87], ![9, 327, 327, 525, 525], 3272493/10^8, 258550845/10^8⟩
theorem cell2722_ok : cell2722.linearCheck = true ∨ cell2722.check = true :=
  Or.inr (by decide +kernel)

def cell2723 : QuadraticCell :=
  ⟨96, ![1, 54, 55, 86, 86], ![9, 327, 333, 519, 519], 3272493/10^8, 267366585/10^8⟩
theorem cell2723_ok : cell2723.linearCheck = true ∨ cell2723.check = true :=
  Or.inl (by decide +kernel)

def cell2724 : QuadraticCell :=
  ⟨96, ![1, 54, 55, 86, 87], ![9, 327, 333, 519, 525], 3272493/10^8, 265958303/10^8⟩
theorem cell2724_ok : cell2724.linearCheck = true ∨ cell2724.check = true :=
  Or.inl (by decide +kernel)

def cell2725 : QuadraticCell :=
  ⟨96, ![1, 54, 55, 87, 87], ![9, 327, 333, 525, 525], 3272493/10^8, 264704345/10^8⟩
theorem cell2725_ok : cell2725.linearCheck = true ∨ cell2725.check = true :=
  Or.inl (by decide +kernel)

def cell2726 : QuadraticCell :=
  ⟨96, ![1, 55, 55, 86, 86], ![9, 333, 333, 519, 519], 3272493/10^8, 273634844/10^8⟩
theorem cell2726_ok : cell2726.linearCheck = true ∨ cell2726.check = true :=
  Or.inl (by decide +kernel)

def cell2727 : QuadraticCell :=
  ⟨96, ![1, 55, 55, 86, 87], ![9, 333, 333, 519, 525], 3272493/10^8, 272180335/10^8⟩
theorem cell2727_ok : cell2727.linearCheck = true ∨ cell2727.check = true :=
  Or.inl (by decide +kernel)

def cell2728 : QuadraticCell :=
  ⟨96, ![1, 55, 55, 87, 87], ![9, 333, 333, 525, 525], 3272493/10^8, 270876142/10^8⟩
theorem cell2728_ok : cell2728.linearCheck = true ∨ cell2728.check = true :=
  Or.inl (by decide +kernel)

def cell2729 : QuadraticCell :=
  ⟨96, ![2, 10, 10, 42, 42], ![15, 63, 63, 255, 255], 3272493/10^8, 270586487/10^8⟩
theorem cell2729_ok : cell2729.linearCheck = true ∨ cell2729.check = true :=
  Or.inl (by decide +kernel)

def cell2730 : QuadraticCell :=
  ⟨96, ![2, 10, 10, 42, 43], ![15, 63, 63, 255, 261], 3272493/10^8, 264412143/10^8⟩
theorem cell2730_ok : cell2730.linearCheck = true ∨ cell2730.check = true :=
  Or.inl (by decide +kernel)

def cell2731 : QuadraticCell :=
  ⟨96, ![2, 10, 10, 43, 43], ![15, 63, 63, 261, 261], 3272493/10^8, 258255994/10^8⟩
theorem cell2731_ok : cell2731.linearCheck = true ∨ cell2731.check = true :=
  Or.inr (by decide +kernel)

def cell2732 : QuadraticCell :=
  ⟨96, ![2, 10, 11, 42, 42], ![15, 63, 69, 255, 255], 3272493/10^8, 271898206/10^8⟩
theorem cell2732_ok : cell2732.linearCheck = true ∨ cell2732.check = true :=
  Or.inl (by decide +kernel)

def cell2733 : QuadraticCell :=
  ⟨96, ![2, 10, 11, 42, 43], ![15, 63, 69, 255, 261], 3272493/10^8, 265673761/10^8⟩
theorem cell2733_ok : cell2733.linearCheck = true ∨ cell2733.check = true :=
  Or.inl (by decide +kernel)

def cell2734 : QuadraticCell :=
  ⟨96, ![2, 10, 11, 43, 43], ![15, 63, 69, 261, 261], 3272493/10^8, 259465033/10^8⟩
theorem cell2734_ok : cell2734.linearCheck = true ∨ cell2734.check = true :=
  Or.inr (by decide +kernel)

def cell2735 : QuadraticCell :=
  ⟨96, ![2, 10, 12, 42, 44], ![15, 63, 75, 255, 267], 3272493/10^8, 260552560/10^8⟩
theorem cell2735_ok : cell2735.linearCheck = true ∨ cell2735.check = true :=
  Or.inr (by decide +kernel)

def cell2736 : QuadraticCell :=
  ⟨96, ![2, 10, 12, 62, 62], ![15, 63, 75, 375, 375], 3272493/10^8, 228042073/10^8⟩
theorem cell2736_ok : cell2736.linearCheck = true ∨ cell2736.check = true :=
  Or.inl (by decide +kernel)

def cell2737 : QuadraticCell :=
  ⟨96, ![2, 10, 13, 42, 44], ![15, 63, 81, 255, 267], 3272493/10^8, 261226529/10^8⟩
theorem cell2737_ok : cell2737.linearCheck = true ∨ cell2737.check = true :=
  Or.inr (by decide +kernel)

def cell2738 : QuadraticCell :=
  ⟨96, ![2, 10, 13, 62, 62], ![15, 63, 81, 375, 375], 3272493/10^8, 222977985/10^8⟩
theorem cell2738_ok : cell2738.linearCheck = true ∨ cell2738.check = true :=
  Or.inl (by decide +kernel)

def cell2739 : QuadraticCell :=
  ⟨96, ![2, 10, 13, 62, 63], ![15, 63, 81, 375, 381], 3272493/10^8, 228534399/10^8⟩
theorem cell2739_ok : cell2739.linearCheck = true ∨ cell2739.check = true :=
  Or.inl (by decide +kernel)

def cell2740 : QuadraticCell :=
  ⟨96, ![2, 10, 30, 32, 76], ![15, 63, 183, 195, 459], 3272493/10^8, 264762107/10^8⟩
theorem cell2740_ok : cell2740.linearCheck = true ∨ cell2740.check = true :=
  Or.inl (by decide +kernel)

def cell2741 : QuadraticCell :=
  ⟨96, ![2, 10, 30, 32, 77], ![15, 63, 183, 195, 465], 3272493/10^8, 270977808/10^8⟩
theorem cell2741_ok : cell2741.linearCheck = true ∨ cell2741.check = true :=
  Or.inl (by decide +kernel)

def cell2742 : QuadraticCell :=
  ⟨96, ![2, 10, 30, 33, 76], ![15, 63, 183, 201, 459], 3272493/10^8, 258230385/10^8⟩
theorem cell2742_ok : cell2742.linearCheck = true ∨ cell2742.check = true :=
  Or.inr (by decide +kernel)

def cell2743 : QuadraticCell :=
  ⟨96, ![2, 10, 30, 33, 77], ![15, 63, 183, 201, 465], 3272493/10^8, 264443200/10^8⟩
theorem cell2743_ok : cell2743.linearCheck = true ∨ cell2743.check = true :=
  Or.inl (by decide +kernel)

def cell2744 : QuadraticCell :=
  ⟨96, ![2, 10, 31, 32, 76], ![15, 63, 189, 195, 459], 3272493/10^8, 258340219/10^8⟩
theorem cell2744_ok : cell2744.linearCheck = true ∨ cell2744.check = true :=
  Or.inr (by decide +kernel)

def cell2745 : QuadraticCell :=
  ⟨96, ![2, 10, 31, 32, 77], ![15, 63, 189, 195, 465], 3272493/10^8, 264546324/10^8⟩
theorem cell2745_ok : cell2745.linearCheck = true ∨ cell2745.check = true :=
  Or.inl (by decide +kernel)

def cell2746 : QuadraticCell :=
  ⟨96, ![2, 10, 31, 33, 77], ![15, 63, 189, 201, 465], 3272493/10^8, 258013375/10^8⟩
theorem cell2746_ok : cell2746.linearCheck = true ∨ cell2746.check = true :=
  Or.inr (by decide +kernel)

def cell2747 : QuadraticCell :=
  ⟨96, ![2, 10, 32, 34, 79], ![15, 63, 195, 207, 477], 3272493/10^8, 257744345/10^8⟩
theorem cell2747_ok : cell2747.linearCheck = true ∨ cell2747.check = true :=
  Or.inr (by decide +kernel)

def cell2748 : QuadraticCell :=
  ⟨96, ![2, 11, 11, 42, 42], ![15, 69, 69, 255, 255], 3272493/10^8, 273360321/10^8⟩
theorem cell2748_ok : cell2748.linearCheck = true ∨ cell2748.check = true :=
  Or.inl (by decide +kernel)

def cell2749 : QuadraticCell :=
  ⟨96, ![2, 11, 11, 42, 43], ![15, 69, 69, 255, 261], 3272493/10^8, 267089791/10^8⟩
theorem cell2749_ok : cell2749.linearCheck = true ∨ cell2749.check = true :=
  Or.inl (by decide +kernel)

def cell2750 : QuadraticCell :=
  ⟨96, ![2, 11, 11, 43, 43], ![15, 69, 69, 261, 261], 3272493/10^8, 260832687/10^8⟩
theorem cell2750_ok : cell2750.linearCheck = true ∨ cell2750.check = true :=
  Or.inr (by decide +kernel)

def cell2751 : QuadraticCell :=
  ⟨96, ![2, 11, 12, 42, 44], ![15, 69, 75, 255, 267], 3272493/10^8, 262068549/10^8⟩
theorem cell2751_ok : cell2751.linearCheck = true ∨ cell2751.check = true :=
  Or.inl (by decide +kernel)

def cell2752 : QuadraticCell :=
  ⟨96, ![2, 11, 12, 42, 45], ![15, 69, 75, 255, 273], 3272493/10^8, 256076483/10^8⟩
theorem cell2752_ok : cell2752.linearCheck = true ∨ cell2752.check = true :=
  Or.inr (by decide +kernel)

def cell2753 : QuadraticCell :=
  ⟨96, ![2, 11, 12, 43, 44], ![15, 69, 75, 261, 267], 3272493/10^8, 255781624/10^8⟩
theorem cell2753_ok : cell2753.linearCheck = true ∨ cell2753.check = true :=
  Or.inr (by decide +kernel)

def cell2754 : QuadraticCell :=
  ⟨96, ![2, 11, 12, 62, 62], ![15, 69, 75, 375, 375], 3272493/10^8, 223568885/10^8⟩
theorem cell2754_ok : cell2754.linearCheck = true ∨ cell2754.check = true :=
  Or.inl (by decide +kernel)

def cell2755 : QuadraticCell :=
  ⟨96, ![2, 11, 12, 62, 63], ![15, 69, 75, 375, 381], 3272493/10^8, 229115739/10^8⟩
theorem cell2755_ok : cell2755.linearCheck = true ∨ cell2755.check = true :=
  Or.inr (by decide +kernel)

def cell2756 : QuadraticCell :=
  ⟨96, ![2, 11, 13, 42, 44], ![15, 69, 81, 255, 267], 3272493/10^8, 262900167/10^8⟩
theorem cell2756_ok : cell2756.linearCheck = true ∨ cell2756.check = true :=
  Or.inl (by decide +kernel)

def cell2757 : QuadraticCell :=
  ⟨96, ![2, 11, 13, 42, 45], ![15, 69, 81, 255, 273], 3272493/10^8, 256844149/10^8⟩
theorem cell2757_ok : cell2757.linearCheck = true ∨ cell2757.check = true :=
  Or.inr (by decide +kernel)

def cell2758 : QuadraticCell :=
  ⟨96, ![2, 11, 13, 43, 44], ![15, 69, 81, 261, 267], 3272493/10^8, 256569754/10^8⟩
theorem cell2758_ok : cell2758.linearCheck = true ∨ cell2758.check = true :=
  Or.inr (by decide +kernel)

def cell2759 : QuadraticCell :=
  ⟨96, ![2, 11, 13, 62, 62], ![15, 69, 81, 375, 375], 3272493/10^8, 218595406/10^8⟩
theorem cell2759_ok : cell2759.linearCheck = true ∨ cell2759.check = true :=
  Or.inl (by decide +kernel)

def cell2760 : QuadraticCell :=
  ⟨96, ![2, 11, 13, 62, 63], ![15, 69, 81, 375, 381], 3272493/10^8, 224075918/10^8⟩
theorem cell2760_ok : cell2760.linearCheck = true ∨ cell2760.check = true :=
  Or.inl (by decide +kernel)

def cell2761 : QuadraticCell :=
  ⟨96, ![2, 11, 13, 63, 63], ![15, 69, 81, 381, 381], 3272493/10^8, 229612119/10^8⟩
theorem cell2761_ok : cell2761.linearCheck = true ∨ cell2761.check = true :=
  Or.inr (by decide +kernel)

def cell2762 : QuadraticCell :=
  ⟨96, ![2, 11, 30, 32, 76], ![15, 69, 183, 195, 459], 3272493/10^8, 264379492/10^8⟩
theorem cell2762_ok : cell2762.linearCheck = true ∨ cell2762.check = true :=
  Or.inl (by decide +kernel)

def cell2763 : QuadraticCell :=
  ⟨96, ![2, 11, 30, 32, 77], ![15, 69, 183, 195, 465], 3272493/10^8, 270543417/10^8⟩
theorem cell2763_ok : cell2763.linearCheck = true ∨ cell2763.check = true :=
  Or.inl (by decide +kernel)

def cell2764 : QuadraticCell :=
  ⟨96, ![2, 11, 30, 33, 76], ![15, 69, 183, 201, 459], 3272493/10^8, 257859755/10^8⟩
theorem cell2764_ok : cell2764.linearCheck = true ∨ cell2764.check = true :=
  Or.inr (by decide +kernel)

def cell2765 : QuadraticCell :=
  ⟨96, ![2, 11, 30, 33, 77], ![15, 69, 183, 201, 465], 3272493/10^8, 264019229/10^8⟩
theorem cell2765_ok : cell2765.linearCheck = true ∨ cell2765.check = true :=
  Or.inl (by decide +kernel)

def cell2766 : QuadraticCell :=
  ⟨96, ![2, 11, 31, 32, 76], ![15, 69, 189, 195, 459], 3272493/10^8, 257991041/10^8⟩
theorem cell2766_ok : cell2766.linearCheck = true ∨ cell2766.check = true :=
  Or.inr (by decide +kernel)

def cell2767 : QuadraticCell :=
  ⟨96, ![2, 11, 31, 32, 77], ![15, 69, 189, 195, 465], 3272493/10^8, 264143317/10^8⟩
theorem cell2767_ok : cell2767.linearCheck = true ∨ cell2767.check = true :=
  Or.inl (by decide +kernel)

def cell2768 : QuadraticCell :=
  ⟨96, ![2, 11, 31, 33, 77], ![15, 69, 189, 201, 465], 3272493/10^8, 257621845/10^8⟩
theorem cell2768_ok : cell2768.linearCheck = true ∨ cell2768.check = true :=
  Or.inr (by decide +kernel)

def cell2769 : QuadraticCell :=
  ⟨96, ![2, 12, 12, 42, 44], ![15, 75, 75, 255, 267], 3272493/10^8, 263322037/10^8⟩
theorem cell2769_ok : cell2769.linearCheck = true ∨ cell2769.check = true :=
  Or.inl (by decide +kernel)

def cell2770 : QuadraticCell :=
  ⟨96, ![2, 12, 12, 42, 45], ![15, 75, 75, 255, 273], 3272493/10^8, 257266700/10^8⟩
theorem cell2770_ok : cell2770.linearCheck = true ∨ cell2770.check = true :=
  Or.inr (by decide +kernel)

def cell2771 : QuadraticCell :=
  ⟨96, ![2, 12, 12, 43, 44], ![15, 75, 75, 261, 267], 3272493/10^8, 256992083/10^8⟩
theorem cell2771_ok : cell2771.linearCheck = true ∨ cell2771.check = true :=
  Or.inr (by decide +kernel)

def cell2772 : QuadraticCell :=
  ⟨96, ![2, 12, 12, 44, 47], ![15, 75, 75, 267, 285], 3272493/10^8, 233436152/10^8⟩
theorem cell2772_ok : cell2772.linearCheck = true ∨ cell2772.check = true :=
  Or.inr (by decide +kernel)

def cell2773 : QuadraticCell :=
  ⟨96, ![2, 12, 12, 45, 46], ![15, 75, 75, 273, 279], 3272493/10^8, 233025586/10^8⟩
theorem cell2773_ok : cell2773.linearCheck = true ∨ cell2773.check = true :=
  Or.inr (by decide +kernel)

def cell2774 : QuadraticCell :=
  ⟨96, ![2, 12, 12, 45, 47], ![15, 75, 75, 273, 285], 3272493/10^8, 227522484/10^8⟩
theorem cell2774_ok : cell2774.linearCheck = true ∨ cell2774.check = true :=
  Or.inl (by decide +kernel)

def cell2775 : QuadraticCell :=
  ⟨96, ![2, 12, 12, 66, 66], ![15, 75, 75, 399, 399], 3272493/10^8, 266102100/10^8⟩
theorem cell2775_ok : cell2775.linearCheck = true ∨ cell2775.check = true :=
  Or.inl (by decide +kernel)

def cell2776 : QuadraticCell :=
  ⟨96, ![2, 12, 12, 66, 67], ![15, 75, 75, 399, 405], 3272493/10^8, 272472588/10^8⟩
theorem cell2776_ok : cell2776.linearCheck = true ∨ cell2776.check = true :=
  Or.inl (by decide +kernel)

def cell2777 : QuadraticCell :=
  ⟨96, ![2, 12, 12, 67, 67], ![15, 75, 75, 405, 405], 3272493/10^8, 278851104/10^8⟩
theorem cell2777_ok : cell2777.linearCheck = true ∨ cell2777.check = true :=
  Or.inl (by decide +kernel)

def cell2778 : QuadraticCell :=
  ⟨96, ![2, 12, 13, 42, 44], ![15, 75, 81, 255, 267], 3272493/10^8, 264311422/10^8⟩
theorem cell2778_ok : cell2778.linearCheck = true ∨ cell2778.check = true :=
  Or.inl (by decide +kernel)

def cell2779 : QuadraticCell :=
  ⟨96, ![2, 12, 13, 42, 45], ![15, 75, 81, 255, 273], 3272493/10^8, 258196372/10^8⟩
theorem cell2779_ok : cell2779.linearCheck = true ∨ cell2779.check = true :=
  Or.inr (by decide +kernel)

def cell2780 : QuadraticCell :=
  ⟨96, ![2, 12, 13, 43, 44], ![15, 75, 81, 261, 267], 3272493/10^8, 257942222/10^8⟩
theorem cell2780_ok : cell2780.linearCheck = true ∨ cell2780.check = true :=
  Or.inr (by decide +kernel)

def cell2781 : QuadraticCell :=
  ⟨96, ![2, 12, 13, 44, 47], ![15, 75, 81, 267, 285], 3272493/10^8, 234096729/10^8⟩
theorem cell2781_ok : cell2781.linearCheck = true ∨ cell2781.check = true :=
  Or.inr (by decide +kernel)

def cell2782 : QuadraticCell :=
  ⟨96, ![2, 12, 13, 45, 46], ![15, 75, 81, 273, 279], 3272493/10^8, 233707252/10^8⟩
theorem cell2782_ok : cell2782.linearCheck = true ∨ cell2782.check = true :=
  Or.inr (by decide +kernel)

def cell2783 : QuadraticCell :=
  ⟨96, ![2, 12, 13, 45, 47], ![15, 75, 81, 273, 285], 3272493/10^8, 228106336/10^8⟩
theorem cell2783_ok : cell2783.linearCheck = true ∨ cell2783.check = true :=
  Or.inl (by decide +kernel)

def cell2784 : QuadraticCell :=
  ⟨96, ![2, 12, 13, 66, 66], ![15, 75, 81, 399, 399], 3272493/10^8, 260827972/10^8⟩
theorem cell2784_ok : cell2784.linearCheck = true ∨ cell2784.check = true :=
  Or.inr (by decide +kernel)

def cell2785 : QuadraticCell :=
  ⟨96, ![2, 12, 13, 66, 67], ![15, 75, 81, 399, 405], 3272493/10^8, 267176142/10^8⟩
theorem cell2785_ok : cell2785.linearCheck = true ∨ cell2785.check = true :=
  Or.inl (by decide +kernel)

def cell2786 : QuadraticCell :=
  ⟨96, ![2, 12, 13, 67, 67], ![15, 75, 81, 405, 405], 3272493/10^8, 273533533/10^8⟩
theorem cell2786_ok : cell2786.linearCheck = true ∨ cell2786.check = true :=
  Or.inl (by decide +kernel)

def cell2787 : QuadraticCell :=
  ⟨96, ![2, 12, 14, 44, 47], ![15, 75, 87, 267, 285], 3272493/10^8, 234512162/10^8⟩
theorem cell2787_ok : cell2787.linearCheck = true ∨ cell2787.check = true :=
  Or.inr (by decide +kernel)

def cell2788 : QuadraticCell :=
  ⟨96, ![2, 12, 14, 45, 46], ![15, 75, 87, 273, 279], 3272493/10^8, 234144095/10^8⟩
theorem cell2788_ok : cell2788.linearCheck = true ∨ cell2788.check = true :=
  Or.inr (by decide +kernel)

def cell2789 : QuadraticCell :=
  ⟨96, ![2, 12, 14, 45, 47], ![15, 75, 87, 273, 285], 3272493/10^8, 228449769/10^8⟩
theorem cell2789_ok : cell2789.linearCheck = true ∨ cell2789.check = true :=
  Or.inl (by decide +kernel)

def cell2790 : QuadraticCell :=
  ⟨96, ![2, 12, 14, 66, 67], ![15, 75, 87, 399, 405], 3272493/10^8, 261688578/10^8⟩
theorem cell2790_ok : cell2790.linearCheck = true ∨ cell2790.check = true :=
  Or.inl (by decide +kernel)

def cell2791 : QuadraticCell :=
  ⟨96, ![2, 12, 14, 67, 67], ![15, 75, 87, 405, 405], 3272493/10^8, 268024844/10^8⟩
theorem cell2791_ok : cell2791.linearCheck = true ∨ cell2791.check = true :=
  Or.inl (by decide +kernel)

def cell2792 : QuadraticCell :=
  ⟨96, ![2, 12, 15, 44, 47], ![15, 75, 93, 267, 285], 3272493/10^8, 234681977/10^8⟩
theorem cell2792_ok : cell2792.linearCheck = true ∨ cell2792.check = true :=
  Or.inr (by decide +kernel)

def cell2793 : QuadraticCell :=
  ⟨96, ![2, 12, 15, 45, 46], ![15, 75, 93, 273, 279], 3272493/10^8, 234335615/10^8⟩
theorem cell2793_ok : cell2793.linearCheck = true ∨ cell2793.check = true :=
  Or.inr (by decide +kernel)

def cell2794 : QuadraticCell :=
  ⟨96, ![2, 12, 15, 45, 47], ![15, 75, 93, 273, 285], 3272493/10^8, 228552399/10^8⟩
theorem cell2794_ok : cell2794.linearCheck = true ∨ cell2794.check = true :=
  Or.inl (by decide +kernel)

def cell2795 : QuadraticCell :=
  ⟨96, ![2, 12, 15, 67, 67], ![15, 75, 93, 405, 405], 3272493/10^8, 262337342/10^8⟩
theorem cell2795_ok : cell2795.linearCheck = true ∨ cell2795.check = true :=
  Or.inl (by decide +kernel)

def cell2796 : QuadraticCell :=
  ⟨96, ![2, 12, 32, 33, 74], ![15, 75, 195, 201, 447], 3272493/10^8, 232947262/10^8⟩
theorem cell2796_ok : cell2796.linearCheck = true ∨ cell2796.check = true :=
  Or.inr (by decide +kernel)

def cell2797 : QuadraticCell :=
  ⟨96, ![2, 12, 32, 35, 76], ![15, 75, 195, 213, 459], 3272493/10^8, 231373936/10^8⟩
theorem cell2797_ok : cell2797.linearCheck = true ∨ cell2797.check = true :=
  Or.inr (by decide +kernel)

def cell2798 : QuadraticCell :=
  ⟨96, ![2, 12, 33, 33, 74], ![15, 75, 201, 201, 447], 3272493/10^8, 226478492/10^8⟩
theorem cell2798_ok : cell2798.linearCheck = true ∨ cell2798.check = true :=
  Or.inl (by decide +kernel)

def cell2799 : QuadraticCell :=
  ⟨96, ![2, 12, 33, 33, 75], ![15, 75, 201, 201, 453], 3272493/10^8, 232094244/10^8⟩
theorem cell2799_ok : cell2799.linearCheck = true ∨ cell2799.check = true :=
  Or.inr (by decide +kernel)

def cell2800 : QuadraticCell :=
  ⟨96, ![2, 12, 33, 34, 76], ![15, 75, 201, 207, 459], 3272493/10^8, 231426270/10^8⟩
theorem cell2800_ok : cell2800.linearCheck = true ∨ cell2800.check = true :=
  Or.inr (by decide +kernel)

def cell2801 : QuadraticCell :=
  ⟨96, ![2, 12, 33, 35, 76], ![15, 75, 201, 213, 459], 3272493/10^8, 224882473/10^8⟩
theorem cell2801_ok : cell2801.linearCheck = true ∨ cell2801.check = true :=
  Or.inl (by decide +kernel)

def cell2802 : QuadraticCell :=
  ⟨96, ![2, 12, 33, 35, 77], ![15, 75, 201, 213, 465], 3272493/10^8, 230947815/10^8⟩
theorem cell2802_ok : cell2802.linearCheck = true ∨ cell2802.check = true :=
  Or.inr (by decide +kernel)

def cell2803 : QuadraticCell :=
  ⟨96, ![2, 12, 34, 34, 76], ![15, 75, 207, 207, 459], 3272493/10^8, 224895824/10^8⟩
theorem cell2803_ok : cell2803.linearCheck = true ∨ cell2803.check = true :=
  Or.inl (by decide +kernel)

def cell2804 : QuadraticCell :=
  ⟨96, ![2, 12, 34, 34, 77], ![15, 75, 207, 207, 465], 3272493/10^8, 230956542/10^8⟩
theorem cell2804_ok : cell2804.linearCheck = true ∨ cell2804.check = true :=
  Or.inr (by decide +kernel)

def cell2805 : QuadraticCell :=
  ⟨96, ![2, 12, 34, 35, 76], ![15, 75, 207, 213, 459], 3272493/10^8, 218352009/10^8⟩
theorem cell2805_ok : cell2805.linearCheck = true ∨ cell2805.check = true :=
  Or.inl (by decide +kernel)

def cell2806 : QuadraticCell :=
  ⟨96, ![2, 12, 34, 35, 77], ![15, 75, 207, 213, 465], 3272493/10^8, 224413164/10^8⟩
theorem cell2806_ok : cell2806.linearCheck = true ∨ cell2806.check = true :=
  Or.inl (by decide +kernel)

def cell2807 : QuadraticCell :=
  ⟨96, ![2, 12, 34, 35, 78], ![15, 75, 207, 213, 471], 3272493/10^8, 230642931/10^8⟩
theorem cell2807_ok : cell2807.linearCheck = true ∨ cell2807.check = true :=
  Or.inr (by decide +kernel)

def cell2808 : QuadraticCell :=
  ⟨96, ![2, 12, 35, 35, 76], ![15, 75, 213, 213, 459], 3272493/10^8, 211808194/10^8⟩
theorem cell2808_ok : cell2808.linearCheck = true ∨ cell2808.check = true :=
  Or.inl (by decide +kernel)

def cell2809 : QuadraticCell :=
  ⟨96, ![2, 12, 35, 35, 77], ![15, 75, 213, 213, 465], 3272493/10^8, 217869813/10^8⟩
theorem cell2809_ok : cell2809.linearCheck = true ∨ cell2809.check = true :=
  Or.inl (by decide +kernel)

def cell2810 : QuadraticCell :=
  ⟨96, ![2, 12, 35, 35, 78], ![15, 75, 213, 213, 471], 3272493/10^8, 224100538/10^8⟩
theorem cell2810_ok : cell2810.linearCheck = true ∨ cell2810.check = true :=
  Or.inl (by decide +kernel)

def cell2811 : QuadraticCell :=
  ⟨96, ![2, 12, 35, 35, 79], ![15, 75, 213, 213, 477], 3272493/10^8, 230461071/10^8⟩
theorem cell2811_ok : cell2811.linearCheck = true ∨ cell2811.check = true :=
  Or.inr (by decide +kernel)

def cell2812 : QuadraticCell :=
  ⟨96, ![2, 13, 13, 42, 44], ![15, 81, 81, 255, 267], 3272493/10^8, 265458479/10^8⟩
theorem cell2812_ok : cell2812.linearCheck = true ∨ cell2812.check = true :=
  Or.inl (by decide +kernel)

def cell2813 : QuadraticCell :=
  ⟨96, ![2, 13, 13, 42, 45], ![15, 81, 81, 255, 273], 3272493/10^8, 259287911/10^8⟩
theorem cell2813_ok : cell2813.linearCheck = true ∨ cell2813.check = true :=
  Or.inr (by decide +kernel)

def cell2814 : QuadraticCell :=
  ⟨96, ![2, 13, 13, 43, 44], ![15, 81, 81, 261, 267], 3272493/10^8, 259054225/10^8⟩
theorem cell2814_ok : cell2814.linearCheck = true ∨ cell2814.check = true :=
  Or.inr (by decide +kernel)

def cell2815 : QuadraticCell :=
  ⟨96, ![2, 13, 13, 44, 47], ![15, 81, 81, 267, 285], 3272493/10^8, 234937785/10^8⟩
theorem cell2815_ok : cell2815.linearCheck = true ∨ cell2815.check = true :=
  Or.inr (by decide +kernel)

def cell2816 : QuadraticCell :=
  ⟨96, ![2, 13, 13, 45, 46], ![15, 81, 81, 273, 279], 3272493/10^8, 234569560/10^8⟩
theorem cell2816_ok : cell2816.linearCheck = true ∨ cell2816.check = true :=
  Or.inr (by decide +kernel)

def cell2817 : QuadraticCell :=
  ⟨96, ![2, 13, 13, 45, 47], ![15, 81, 81, 273, 285], 3272493/10^8, 228875868/10^8⟩
theorem cell2817_ok : cell2817.linearCheck = true ∨ cell2817.check = true :=
  Or.inr (by decide +kernel)

def cell2818 : QuadraticCell :=
  ⟨96, ![2, 13, 13, 64, 64], ![15, 81, 81, 387, 387], 3272493/10^8, 231328858/10^8⟩
theorem cell2818_ok : cell2818.linearCheck = true ∨ cell2818.check = true :=
  Or.inr (by decide +kernel)

def cell2819 : QuadraticCell :=
  ⟨96, ![2, 13, 13, 66, 67], ![15, 81, 81, 399, 405], 3272493/10^8, 261936087/10^8⟩
theorem cell2819_ok : cell2819.linearCheck = true ∨ cell2819.check = true :=
  Or.inl (by decide +kernel)

def cell2820 : QuadraticCell :=
  ⟨96, ![2, 13, 13, 67, 67], ![15, 81, 81, 405, 405], 3272493/10^8, 268270186/10^8⟩
theorem cell2820_ok : cell2820.linearCheck = true ∨ cell2820.check = true :=
  Or.inl (by decide +kernel)

def cell2821 : QuadraticCell :=
  ⟨96, ![2, 13, 14, 45, 47], ![15, 81, 87, 273, 285], 3272493/10^8, 229404489/10^8⟩
theorem cell2821_ok : cell2821.linearCheck = true ∨ cell2821.check = true :=
  Or.inr (by decide +kernel)

def cell2822 : QuadraticCell :=
  ⟨96, ![2, 13, 14, 67, 67], ![15, 81, 87, 405, 405], 3272493/10^8, 262813765/10^8⟩
theorem cell2822_ok : cell2822.linearCheck = true ∨ cell2822.check = true :=
  Or.inl (by decide +kernel)

def cell2823 : QuadraticCell :=
  ⟨96, ![2, 13, 15, 45, 47], ![15, 81, 93, 273, 285], 3272493/10^8, 229691602/10^8⟩
theorem cell2823_ok : cell2823.linearCheck = true ∨ cell2823.check = true :=
  Or.inr (by decide +kernel)

def cell2824 : QuadraticCell :=
  ⟨96, ![2, 13, 32, 33, 74], ![15, 81, 195, 201, 447], 3272493/10^8, 232304694/10^8⟩
theorem cell2824_ok : cell2824.linearCheck = true ∨ cell2824.check = true :=
  Or.inr (by decide +kernel)

def cell2825 : QuadraticCell :=
  ⟨96, ![2, 13, 32, 35, 76], ![15, 81, 195, 213, 459], 3272493/10^8, 230571273/10^8⟩
theorem cell2825_ok : cell2825.linearCheck = true ∨ cell2825.check = true :=
  Or.inr (by decide +kernel)

def cell2826 : QuadraticCell :=
  ⟨96, ![2, 13, 33, 33, 74], ![15, 81, 201, 201, 447], 3272493/10^8, 225866592/10^8⟩
theorem cell2826_ok : cell2826.linearCheck = true ∨ cell2826.check = true :=
  Or.inl (by decide +kernel)

def cell2827 : QuadraticCell :=
  ⟨96, ![2, 13, 33, 33, 75], ![15, 81, 201, 201, 453], 3272493/10^8, 231384554/10^8⟩
theorem cell2827_ok : cell2827.linearCheck = true ∨ cell2827.check = true :=
  Or.inr (by decide +kernel)

def cell2828 : QuadraticCell :=
  ⟨96, ![2, 13, 33, 34, 76], ![15, 81, 201, 207, 459], 3272493/10^8, 230647610/10^8⟩
theorem cell2828_ok : cell2828.linearCheck = true ∨ cell2828.check = true :=
  Or.inr (by decide +kernel)

def cell2829 : QuadraticCell :=
  ⟨96, ![2, 13, 33, 35, 76], ![15, 81, 201, 213, 459], 3272493/10^8, 224106017/10^8⟩
theorem cell2829_ok : cell2829.linearCheck = true ∨ cell2829.check = true :=
  Or.inl (by decide +kernel)

def cell2830 : QuadraticCell :=
  ⟨96, ![2, 13, 33, 35, 77], ![15, 81, 201, 213, 465], 3272493/10^8, 230098787/10^8⟩
theorem cell2830_ok : cell2830.linearCheck = true ∨ cell2830.check = true :=
  Or.inr (by decide +kernel)

def cell2831 : QuadraticCell :=
  ⟨96, ![2, 13, 34, 34, 76], ![15, 81, 207, 207, 459], 3272493/10^8, 224131750/10^8⟩
theorem cell2831_ok : cell2831.linearCheck = true ∨ cell2831.check = true :=
  Or.inl (by decide +kernel)

def cell2832 : QuadraticCell :=
  ⟨96, ![2, 13, 34, 34, 77], ![15, 81, 207, 207, 465], 3272493/10^8, 230119560/10^8⟩
theorem cell2832_ok : cell2832.linearCheck = true ∨ cell2832.check = true :=
  Or.inr (by decide +kernel)

def cell2833 : QuadraticCell :=
  ⟨96, ![2, 13, 34, 35, 76], ![15, 81, 207, 213, 459], 3272493/10^8, 217590643/10^8⟩
theorem cell2833_ok : cell2833.linearCheck = true ∨ cell2833.check = true :=
  Or.inl (by decide +kernel)

def cell2834 : QuadraticCell :=
  ⟨96, ![2, 13, 34, 35, 77], ![15, 81, 207, 213, 465], 3272493/10^8, 223576687/10^8⟩
theorem cell2834_ok : cell2834.linearCheck = true ∨ cell2834.check = true :=
  Or.inl (by decide +kernel)

def cell2835 : QuadraticCell :=
  ⟨96, ![2, 13, 34, 35, 78], ![15, 81, 207, 213, 471], 3272493/10^8, 229746707/10^8⟩
theorem cell2835_ok : cell2835.linearCheck = true ∨ cell2835.check = true :=
  Or.inr (by decide +kernel)

def cell2836 : QuadraticCell :=
  ⟨96, ![2, 13, 35, 35, 76], ![15, 81, 213, 213, 459], 3272493/10^8, 211049704/10^8⟩
theorem cell2836_ok : cell2836.linearCheck = true ∨ cell2836.check = true :=
  Or.inl (by decide +kernel)

def cell2837 : QuadraticCell :=
  ⟨96, ![2, 13, 35, 35, 77], ![15, 81, 213, 213, 465], 3272493/10^8, 217033870/10^8⟩
theorem cell2837_ok : cell2837.linearCheck = true ∨ cell2837.check = true :=
  Or.inl (by decide +kernel)

def cell2838 : QuadraticCell :=
  ⟨96, ![2, 13, 35, 35, 78], ![15, 81, 213, 213, 471], 3272493/10^8, 223203085/10^8⟩
theorem cell2838_ok : cell2838.linearCheck = true ∨ cell2838.check = true :=
  Or.inl (by decide +kernel)

def cell2839 : QuadraticCell :=
  ⟨96, ![2, 13, 35, 35, 79], ![15, 81, 213, 213, 477], 3272493/10^8, 229517096/10^8⟩
theorem cell2839_ok : cell2839.linearCheck = true ∨ cell2839.check = true :=
  Or.inr (by decide +kernel)

def cell2840 : QuadraticCell :=
  ⟨96, ![2, 14, 14, 46, 46], ![15, 87, 87, 279, 279], 3272493/10^8, 229938738/10^8⟩
theorem cell2840_ok : cell2840.linearCheck = true ∨ cell2840.check = true :=
  Or.inr (by decide +kernel)

def cell2841 : QuadraticCell :=
  ⟨96, ![2, 14, 14, 46, 47], ![15, 87, 87, 279, 285], 3272493/10^8, 224105792/10^8⟩
theorem cell2841_ok : cell2841.linearCheck = true ∨ cell2841.check = true :=
  Or.inl (by decide +kernel)

def cell2842 : QuadraticCell :=
  ⟨96, ![2, 14, 14, 47, 47], ![15, 87, 87, 285, 285], 3272493/10^8, 218313151/10^8⟩
theorem cell2842_ok : cell2842.linearCheck = true ∨ cell2842.check = true :=
  Or.inl (by decide +kernel)

def cell2843 : QuadraticCell :=
  ⟨96, ![2, 14, 14, 64, 64], ![15, 87, 87, 387, 387], 3272493/10^8, 220894387/10^8⟩
theorem cell2843_ok : cell2843.linearCheck = true ∨ cell2843.check = true :=
  Or.inl (by decide +kernel)

def cell2844 : QuadraticCell :=
  ⟨96, ![2, 14, 14, 64, 65], ![15, 87, 87, 387, 393], 3272493/10^8, 226749885/10^8⟩
theorem cell2844_ok : cell2844.linearCheck = true ∨ cell2844.check = true :=
  Or.inl (by decide +kernel)

def cell2845 : QuadraticCell :=
  ⟨96, ![2, 14, 15, 46, 46], ![15, 87, 93, 279, 279], 3272493/10^8, 230421435/10^8⟩
theorem cell2845_ok : cell2845.linearCheck = true ∨ cell2845.check = true :=
  Or.inr (by decide +kernel)

def cell2846 : QuadraticCell :=
  ⟨96, ![2, 14, 15, 46, 47], ![15, 87, 93, 279, 285], 3272493/10^8, 224505677/10^8⟩
theorem cell2846_ok : cell2846.linearCheck = true ∨ cell2846.check = true :=
  Or.inl (by decide +kernel)

def cell2847 : QuadraticCell :=
  ⟨96, ![2, 14, 15, 47, 47], ![15, 87, 93, 285, 285], 3272493/10^8, 218625716/10^8⟩
theorem cell2847_ok : cell2847.linearCheck = true ∨ cell2847.check = true :=
  Or.inl (by decide +kernel)

def cell2848 : QuadraticCell :=
  ⟨96, ![2, 14, 15, 64, 64], ![15, 87, 93, 387, 387], 3272493/10^8, 215526170/10^8⟩
theorem cell2848_ok : cell2848.linearCheck = true ∨ cell2848.check = true :=
  Or.inl (by decide +kernel)

def cell2849 : QuadraticCell :=
  ⟨96, ![2, 14, 15, 64, 65], ![15, 87, 93, 387, 393], 3272493/10^8, 221331876/10^8⟩
theorem cell2849_ok : cell2849.linearCheck = true ∨ cell2849.check = true :=
  Or.inl (by decide +kernel)

def cell2850 : QuadraticCell :=
  ⟨96, ![2, 14, 15, 65, 65], ![15, 87, 93, 393, 393], 3272493/10^8, 227177710/10^8⟩
theorem cell2850_ok : cell2850.linearCheck = true ∨ cell2850.check = true :=
  Or.inl (by decide +kernel)

def cell2851 : QuadraticCell :=
  ⟨96, ![2, 14, 32, 34, 74], ![15, 87, 195, 207, 447], 3272493/10^8, 224940629/10^8⟩
theorem cell2851_ok : cell2851.linearCheck = true ∨ cell2851.check = true :=
  Or.inl (by decide +kernel)

def cell2852 : QuadraticCell :=
  ⟨96, ![2, 14, 32, 34, 75], ![15, 87, 195, 207, 453], 3272493/10^8, 230363247/10^8⟩
theorem cell2852_ok : cell2852.linearCheck = true ∨ cell2852.check = true :=
  Or.inr (by decide +kernel)

def cell2853 : QuadraticCell :=
  ⟨96, ![2, 14, 32, 35, 74], ![15, 87, 195, 213, 447], 3272493/10^8, 218417608/10^8⟩
theorem cell2853_ok : cell2853.linearCheck = true ∨ cell2853.check = true :=
  Or.inl (by decide +kernel)

def cell2854 : QuadraticCell :=
  ⟨96, ![2, 14, 32, 35, 75], ![15, 87, 195, 213, 453], 3272493/10^8, 223832574/10^8⟩
theorem cell2854_ok : cell2854.linearCheck = true ∨ cell2854.check = true :=
  Or.inl (by decide +kernel)

def cell2855 : QuadraticCell :=
  ⟨96, ![2, 14, 33, 34, 74], ![15, 87, 201, 207, 447], 3272493/10^8, 218544097/10^8⟩
theorem cell2855_ok : cell2855.linearCheck = true ∨ cell2855.check = true :=
  Or.inl (by decide +kernel)

def cell2856 : QuadraticCell :=
  ⟨96, ![2, 14, 33, 34, 75], ![15, 87, 201, 207, 453], 3272493/10^8, 223944942/10^8⟩
theorem cell2856_ok : cell2856.linearCheck = true ∨ cell2856.check = true :=
  Or.inl (by decide +kernel)

def cell2857 : QuadraticCell :=
  ⟨96, ![2, 14, 33, 35, 74], ![15, 87, 201, 213, 447], 3272493/10^8, 212024520/10^8⟩
theorem cell2857_ok : cell2857.linearCheck = true ∨ cell2857.check = true :=
  Or.inl (by decide +kernel)

def cell2858 : QuadraticCell :=
  ⟨96, ![2, 14, 33, 35, 75], ![15, 87, 201, 213, 453], 3272493/10^8, 217416750/10^8⟩
theorem cell2858_ok : cell2858.linearCheck = true ∨ cell2858.check = true :=
  Or.inl (by decide +kernel)

def cell2859 : QuadraticCell :=
  ⟨96, ![2, 14, 34, 34, 76], ![15, 87, 207, 207, 459], 3272493/10^8, 223130890/10^8⟩
theorem cell2859_ok : cell2859.linearCheck = true ∨ cell2859.check = true :=
  Or.inl (by decide +kernel)

def cell2860 : QuadraticCell :=
  ⟨96, ![2, 14, 34, 34, 77], ![15, 87, 207, 207, 465], 3272493/10^8, 229041010/10^8⟩
theorem cell2860_ok : cell2860.linearCheck = true ∨ cell2860.check = true :=
  Or.inr (by decide +kernel)

def cell2861 : QuadraticCell :=
  ⟨96, ![2, 14, 34, 35, 76], ![15, 87, 207, 213, 459], 3272493/10^8, 216598128/10^8⟩
theorem cell2861_ok : cell2861.linearCheck = true ∨ cell2861.check = true :=
  Or.inl (by decide +kernel)

def cell2862 : QuadraticCell :=
  ⟨96, ![2, 14, 34, 35, 77], ![15, 87, 207, 213, 465], 3272493/10^8, 222503967/10^8⟩
theorem cell2862_ok : cell2862.linearCheck = true ∨ cell2862.check = true :=
  Or.inl (by decide +kernel)

def cell2863 : QuadraticCell :=
  ⟨96, ![2, 14, 34, 35, 78], ![15, 87, 207, 213, 471], 3272493/10^8, 228609292/10^8⟩
theorem cell2863_ok : cell2863.linearCheck = true ∨ cell2863.check = true :=
  Or.inr (by decide +kernel)

def cell2864 : QuadraticCell :=
  ⟨96, ![2, 14, 35, 35, 76], ![15, 87, 213, 213, 459], 3272493/10^8, 210066053/10^8⟩
theorem cell2864_ok : cell2864.linearCheck = true ∨ cell2864.check = true :=
  Or.inl (by decide +kernel)

def cell2865 : QuadraticCell :=
  ⟨96, ![2, 14, 35, 35, 77], ![15, 87, 213, 213, 465], 3272493/10^8, 215967333/10^8⟩
theorem cell2865_ok : cell2865.linearCheck = true ∨ cell2865.check = true :=
  Or.inl (by decide +kernel)

def cell2866 : QuadraticCell :=
  ⟨96, ![2, 14, 35, 35, 78], ![15, 87, 213, 213, 471], 3272493/10^8, 222069773/10^8⟩
theorem cell2866_ok : cell2866.linearCheck = true ∨ cell2866.check = true :=
  Or.inl (by decide +kernel)

def cell2867 : QuadraticCell :=
  ⟨96, ![2, 14, 35, 35, 79], ![15, 87, 213, 213, 477], 3272493/10^8, 228332181/10^8⟩
theorem cell2867_ok : cell2867.linearCheck = true ∨ cell2867.check = true :=
  Or.inl (by decide +kernel)

def cell2868 : QuadraticCell :=
  ⟨96, ![2, 15, 15, 46, 46], ![15, 93, 93, 279, 279], 3272493/10^8, 231088502/10^8⟩
theorem cell2868_ok : cell2868.linearCheck = true ∨ cell2868.check = true :=
  Or.inr (by decide +kernel)

def cell2869 : QuadraticCell :=
  ⟨96, ![2, 15, 15, 46, 47], ![15, 93, 93, 279, 285], 3272493/10^8, 225095170/10^8⟩
theorem cell2869_ok : cell2869.linearCheck = true ∨ cell2869.check = true :=
  Or.inl (by decide +kernel)

def cell2870 : QuadraticCell :=
  ⟨96, ![2, 15, 15, 47, 47], ![15, 93, 93, 285, 285], 3272493/10^8, 219133334/10^8⟩
theorem cell2870_ok : cell2870.linearCheck = true ∨ cell2870.check = true :=
  Or.inl (by decide +kernel)

def cell2871 : QuadraticCell :=
  ⟨96, ![2, 15, 15, 64, 64], ![15, 93, 93, 387, 387], 3272493/10^8, 210224577/10^8⟩
theorem cell2871_ok : cell2871.linearCheck = true ∨ cell2871.check = true :=
  Or.inl (by decide +kernel)

def cell2872 : QuadraticCell :=
  ⟨96, ![2, 15, 15, 64, 65], ![15, 93, 93, 387, 393], 3272493/10^8, 215976229/10^8⟩
theorem cell2872_ok : cell2872.linearCheck = true ∨ cell2872.check = true :=
  Or.inl (by decide +kernel)

def cell2873 : QuadraticCell :=
  ⟨96, ![2, 15, 15, 65, 65], ![15, 93, 93, 393, 393], 3272493/10^8, 221771806/10^8⟩
theorem cell2873_ok : cell2873.linearCheck = true ∨ cell2873.check = true :=
  Or.inl (by decide +kernel)

def cell2874 : QuadraticCell :=
  ⟨96, ![2, 15, 32, 34, 74], ![15, 93, 195, 207, 447], 3272493/10^8, 223840844/10^8⟩
theorem cell2874_ok : cell2874.linearCheck = true ∨ cell2874.check = true :=
  Or.inl (by decide +kernel)

def cell2875 : QuadraticCell :=
  ⟨96, ![2, 15, 32, 34, 75], ![15, 93, 195, 207, 453], 3272493/10^8, 229157377/10^8⟩
theorem cell2875_ok : cell2875.linearCheck = true ∨ cell2875.check = true :=
  Or.inr (by decide +kernel)

def cell2876 : QuadraticCell :=
  ⟨96, ![2, 15, 32, 35, 74], ![15, 93, 195, 213, 447], 3272493/10^8, 217335810/10^8⟩
theorem cell2876_ok : cell2876.linearCheck = true ∨ cell2876.check = true :=
  Or.inl (by decide +kernel)

def cell2877 : QuadraticCell :=
  ⟨96, ![2, 15, 32, 35, 75], ![15, 93, 195, 213, 453], 3272493/10^8, 222641113/10^8⟩
theorem cell2877_ok : cell2877.linearCheck = true ∨ cell2877.check = true :=
  Or.inl (by decide +kernel)

def cell2878 : QuadraticCell :=
  ⟨96, ![2, 15, 33, 34, 74], ![15, 93, 201, 207, 447], 3272493/10^8, 217487317/10^8⟩
theorem cell2878_ok : cell2878.linearCheck = true ∨ cell2878.check = true :=
  Or.inl (by decide +kernel)

def cell2879 : QuadraticCell :=
  ⟨96, ![2, 15, 33, 34, 75], ![15, 93, 201, 207, 453], 3272493/10^8, 222777892/10^8⟩
theorem cell2879_ok : cell2879.linearCheck = true ∨ cell2879.check = true :=
  Or.inl (by decide +kernel)

def cell2880 : QuadraticCell :=
  ⟨96, ![2, 15, 33, 35, 74], ![15, 93, 201, 213, 447], 3272493/10^8, 210987616/10^8⟩
theorem cell2880_ok : cell2880.linearCheck = true ∨ cell2880.check = true :=
  Or.inl (by decide +kernel)

def cell2881 : QuadraticCell :=
  ⟨96, ![2, 15, 33, 35, 75], ![15, 93, 201, 213, 453], 3272493/10^8, 216265719/10^8⟩
theorem cell2881_ok : cell2881.linearCheck = true ∨ cell2881.check = true :=
  Or.inl (by decide +kernel)

def cell2882 : QuadraticCell :=
  ⟨96, ![2, 15, 34, 34, 76], ![15, 93, 207, 207, 459], 3272493/10^8, 221894360/10^8⟩
theorem cell2882_ok : cell2882.linearCheck = true ∨ cell2882.check = true :=
  Or.inl (by decide +kernel)

def cell2883 : QuadraticCell :=
  ⟨96, ![2, 15, 34, 34, 77], ![15, 93, 207, 207, 465], 3272493/10^8, 227722113/10^8⟩
theorem cell2883_ok : cell2883.linearCheck = true ∨ cell2883.check = true :=
  Or.inl (by decide +kernel)

def cell2884 : QuadraticCell :=
  ⟨96, ![2, 15, 34, 35, 76], ![15, 93, 207, 213, 459], 3272493/10^8, 215375551/10^8⟩
theorem cell2884_ok : cell2884.linearCheck = true ∨ cell2884.check = true :=
  Or.inl (by decide +kernel)

def cell2885 : QuadraticCell :=
  ⟨96, ![2, 15, 34, 35, 77], ![15, 93, 207, 213, 465], 3272493/10^8, 221196197/10^8⟩
theorem cell2885_ok : cell2885.linearCheck = true ∨ cell2885.check = true :=
  Or.inl (by decide +kernel)

def cell2886 : QuadraticCell :=
  ⟨96, ![2, 15, 34, 35, 78], ![15, 93, 207, 213, 471], 3272493/10^8, 227231974/10^8⟩
theorem cell2886_ok : cell2886.linearCheck = true ∨ cell2886.check = true :=
  Or.inl (by decide +kernel)

def cell2887 : QuadraticCell :=
  ⟨96, ![2, 15, 35, 35, 76], ![15, 93, 213, 213, 459], 3272493/10^8, 208858305/10^8⟩
theorem cell2887_ok : cell2887.linearCheck = true ∨ cell2887.check = true :=
  Or.inl (by decide +kernel)

def cell2888 : QuadraticCell :=
  ⟨96, ![2, 15, 35, 35, 77], ![15, 93, 213, 213, 465], 3272493/10^8, 214671372/10^8⟩
theorem cell2888_ok : cell2888.linearCheck = true ∨ cell2888.check = true :=
  Or.inl (by decide +kernel)

def cell2889 : QuadraticCell :=
  ⟨96, ![2, 15, 35, 35, 78], ![15, 93, 213, 213, 471], 3272493/10^8, 220701863/10^8⟩
theorem cell2889_ok : cell2889.linearCheck = true ∨ cell2889.check = true :=
  Or.inl (by decide +kernel)

def cell2890 : QuadraticCell :=
  ⟨96, ![2, 15, 35, 35, 79], ![15, 93, 213, 213, 477], 3272493/10^8, 226907672/10^8⟩
theorem cell2890_ok : cell2890.linearCheck = true ∨ cell2890.check = true :=
  Or.inl (by decide +kernel)

def cell2891 : QuadraticCell :=
  ⟨96, ![2, 18, 64, 66, 84], ![15, 111, 387, 399, 507], 3272493/10^8, 264723618/10^8⟩
theorem cell2891_ok : cell2891.linearCheck = true ∨ cell2891.check = true :=
  Or.inl (by decide +kernel)

def cell2892 : QuadraticCell :=
  ⟨96, ![2, 18, 64, 66, 85], ![15, 111, 387, 399, 513], 3272493/10^8, 265854537/10^8⟩
theorem cell2892_ok : cell2892.linearCheck = true ∨ cell2892.check = true :=
  Or.inl (by decide +kernel)

def cell2893 : QuadraticCell :=
  ⟨96, ![2, 18, 64, 67, 84], ![15, 111, 387, 405, 507], 3272493/10^8, 271097515/10^8⟩
theorem cell2893_ok : cell2893.linearCheck = true ∨ cell2893.check = true :=
  Or.inl (by decide +kernel)

def cell2894 : QuadraticCell :=
  ⟨96, ![2, 18, 64, 67, 85], ![15, 111, 387, 405, 513], 3272493/10^8, 272262149/10^8⟩
theorem cell2894_ok : cell2894.linearCheck = true ∨ cell2894.check = true :=
  Or.inl (by decide +kernel)

def cell2895 : QuadraticCell :=
  ⟨96, ![2, 18, 65, 66, 84], ![15, 111, 393, 399, 507], 3272493/10^8, 271235360/10^8⟩
theorem cell2895_ok : cell2895.linearCheck = true ∨ cell2895.check = true :=
  Or.inl (by decide +kernel)

def cell2896 : QuadraticCell :=
  ⟨96, ![2, 18, 65, 66, 85], ![15, 111, 393, 399, 513], 3272493/10^8, 272379932/10^8⟩
theorem cell2896_ok : cell2896.linearCheck = true ∨ cell2896.check = true :=
  Or.inl (by decide +kernel)

def cell2897 : QuadraticCell :=
  ⟨96, ![2, 18, 65, 67, 84], ![15, 111, 393, 405, 507], 3272493/10^8, 277612679/10^8⟩
theorem cell2897_ok : cell2897.linearCheck = true ∨ cell2897.check = true :=
  Or.inl (by decide +kernel)

def cell2898 : QuadraticCell :=
  ⟨96, ![2, 18, 65, 67, 85], ![15, 111, 393, 405, 513], 3272493/10^8, 278789851/10^8⟩
theorem cell2898_ok : cell2898.linearCheck = true ∨ cell2898.check = true :=
  Or.inl (by decide +kernel)

def cell2899 : QuadraticCell :=
  ⟨96, ![2, 19, 64, 66, 85], ![15, 117, 387, 399, 513], 3272493/10^8, 259453724/10^8⟩
theorem cell2899_ok : cell2899.linearCheck = true ∨ cell2899.check = true :=
  Or.inr (by decide +kernel)

def cell2900 : QuadraticCell :=
  ⟨96, ![2, 19, 64, 67, 84], ![15, 117, 387, 405, 507], 3272493/10^8, 264723618/10^8⟩
theorem cell2900_ok : cell2900.linearCheck = true ∨ cell2900.check = true :=
  Or.inl (by decide +kernel)

def cell2901 : QuadraticCell :=
  ⟨96, ![2, 19, 64, 67, 85], ![15, 117, 387, 405, 513], 3272493/10^8, 265854537/10^8⟩
theorem cell2901_ok : cell2901.linearCheck = true ∨ cell2901.check = true :=
  Or.inl (by decide +kernel)

def cell2902 : QuadraticCell :=
  ⟨96, ![2, 19, 65, 66, 84], ![15, 117, 393, 399, 507], 3272493/10^8, 264866164/10^8⟩
theorem cell2902_ok : cell2902.linearCheck = true ∨ cell2902.check = true :=
  Or.inl (by decide +kernel)

def cell2903 : QuadraticCell :=
  ⟨96, ![2, 19, 65, 66, 85], ![15, 117, 393, 399, 513], 3272493/10^8, 265976535/10^8⟩
theorem cell2903_ok : cell2903.linearCheck = true ∨ cell2903.check = true :=
  Or.inl (by decide +kernel)

def cell2904 : QuadraticCell :=
  ⟨96, ![2, 19, 65, 67, 84], ![15, 117, 393, 405, 507], 3272493/10^8, 271235360/10^8⟩
theorem cell2904_ok : cell2904.linearCheck = true ∨ cell2904.check = true :=
  Or.inl (by decide +kernel)

def cell2905 : QuadraticCell :=
  ⟨96, ![2, 19, 65, 67, 85], ![15, 117, 393, 405, 513], 3272493/10^8, 272379932/10^8⟩
theorem cell2905_ok : cell2905.linearCheck = true ∨ cell2905.check = true :=
  Or.inl (by decide +kernel)

def cell2906 : QuadraticCell :=
  ⟨96, ![2, 20, 30, 32, 52], ![15, 123, 183, 195, 315], 3272493/10^8, 262563923/10^8⟩
theorem cell2906_ok : cell2906.linearCheck = true ∨ cell2906.check = true :=
  Or.inl (by decide +kernel)

def cell2907 : QuadraticCell :=
  ⟨96, ![2, 20, 30, 32, 53], ![15, 123, 183, 195, 321], 3272493/10^8, 256681228/10^8⟩
theorem cell2907_ok : cell2907.linearCheck = true ∨ cell2907.check = true :=
  Or.inr (by decide +kernel)

def cell2908 : QuadraticCell :=
  ⟨96, ![2, 20, 30, 33, 52], ![15, 123, 183, 201, 315], 3272493/10^8, 258347651/10^8⟩
theorem cell2908_ok : cell2908.linearCheck = true ∨ cell2908.check = true :=
  Or.inr (by decide +kernel)

def cell2909 : QuadraticCell :=
  ⟨96, ![2, 20, 31, 32, 52], ![15, 123, 189, 195, 315], 3272493/10^8, 259042282/10^8⟩
theorem cell2909_ok : cell2909.linearCheck = true ∨ cell2909.check = true :=
  Or.inr (by decide +kernel)

def cell2910 : QuadraticCell :=
  ⟨96, ![2, 20, 32, 33, 55], ![15, 123, 195, 201, 333], 3272493/10^8, 233791744/10^8⟩
theorem cell2910_ok : cell2910.linearCheck = true ∨ cell2910.check = true :=
  Or.inr (by decide +kernel)

def cell2911 : QuadraticCell :=
  ⟨96, ![2, 20, 32, 34, 50], ![15, 123, 195, 207, 303], 3272493/10^8, 259689361/10^8⟩
theorem cell2911_ok : cell2911.linearCheck = true ∨ cell2911.check = true :=
  Or.inr (by decide +kernel)

def cell2912 : QuadraticCell :=
  ⟨96, ![2, 20, 32, 34, 55], ![15, 123, 195, 207, 333], 3272493/10^8, 229384732/10^8⟩
theorem cell2912_ok : cell2912.linearCheck = true ∨ cell2912.check = true :=
  Or.inr (by decide +kernel)

def cell2913 : QuadraticCell :=
  ⟨96, ![2, 20, 32, 35, 54], ![15, 123, 195, 213, 327], 3272493/10^8, 230493647/10^8⟩
theorem cell2913_ok : cell2913.linearCheck = true ∨ cell2913.check = true :=
  Or.inr (by decide +kernel)

def cell2914 : QuadraticCell :=
  ⟨96, ![2, 20, 32, 35, 55], ![15, 123, 195, 213, 333], 3272493/10^8, 224765498/10^8⟩
theorem cell2914_ok : cell2914.linearCheck = true ∨ cell2914.check = true :=
  Or.inl (by decide +kernel)

def cell2915 : QuadraticCell :=
  ⟨96, ![2, 20, 33, 33, 55], ![15, 123, 201, 201, 333], 3272493/10^8, 229713606/10^8⟩
theorem cell2915_ok : cell2915.linearCheck = true ∨ cell2915.check = true :=
  Or.inr (by decide +kernel)

def cell2916 : QuadraticCell :=
  ⟨96, ![2, 20, 33, 34, 54], ![15, 123, 201, 207, 327], 3272493/10^8, 231152235/10^8⟩
theorem cell2916_ok : cell2916.linearCheck = true ∨ cell2916.check = true :=
  Or.inr (by decide +kernel)

def cell2917 : QuadraticCell :=
  ⟨96, ![2, 20, 33, 34, 55], ![15, 123, 201, 207, 333], 3272493/10^8, 225416451/10^8⟩
theorem cell2917_ok : cell2917.linearCheck = true ∨ cell2917.check = true :=
  Or.inl (by decide +kernel)

def cell2918 : QuadraticCell :=
  ⟨96, ![2, 20, 33, 35, 54], ![15, 123, 201, 213, 327], 3272493/10^8, 226707464/10^8⟩
theorem cell2918_ok : cell2918.linearCheck = true ∨ cell2918.check = true :=
  Or.inl (by decide +kernel)

def cell2919 : QuadraticCell :=
  ⟨96, ![2, 20, 33, 35, 55], ![15, 123, 201, 213, 333], 3272493/10^8, 220906452/10^8⟩
theorem cell2919_ok : cell2919.linearCheck = true ∨ cell2919.check = true :=
  Or.inl (by decide +kernel)

def cell2920 : QuadraticCell :=
  ⟨96, ![2, 20, 34, 34, 54], ![15, 123, 207, 207, 327], 3272493/10^8, 227034196/10^8⟩
theorem cell2920_ok : cell2920.linearCheck = true ∨ cell2920.check = true :=
  Or.inl (by decide +kernel)

def cell2921 : QuadraticCell :=
  ⟨96, ![2, 20, 34, 34, 55], ![15, 123, 207, 207, 333], 3272493/10^8, 221229416/10^8⟩
theorem cell2921_ok : cell2921.linearCheck = true ∨ cell2921.check = true :=
  Or.inl (by decide +kernel)

def cell2922 : QuadraticCell :=
  ⟨96, ![2, 20, 34, 35, 54], ![15, 123, 207, 213, 327], 3272493/10^8, 222699134/10^8⟩
theorem cell2922_ok : cell2922.linearCheck = true ∨ cell2922.check = true :=
  Or.inl (by decide +kernel)

def cell2923 : QuadraticCell :=
  ⟨96, ![2, 20, 34, 35, 55], ![15, 123, 207, 213, 333], 3272493/10^8, 216829423/10^8⟩
theorem cell2923_ok : cell2923.linearCheck = true ∨ cell2923.check = true :=
  Or.inl (by decide +kernel)

def cell2924 : QuadraticCell :=
  ⟨96, ![2, 20, 35, 35, 54], ![15, 123, 213, 213, 327], 3272493/10^8, 218474084/10^8⟩
theorem cell2924_ok : cell2924.linearCheck = true ∨ cell2924.check = true :=
  Or.inl (by decide +kernel)

def cell2925 : QuadraticCell :=
  ⟨96, ![2, 20, 35, 35, 55], ![15, 123, 213, 213, 333], 3272493/10^8, 212539845/10^8⟩
theorem cell2925_ok : cell2925.linearCheck = true ∨ cell2925.check = true :=
  Or.inl (by decide +kernel)

def cell2926 : QuadraticCell :=
  ⟨96, ![2, 20, 62, 64, 84], ![15, 123, 375, 387, 507], 3272493/10^8, 226109292/10^8⟩
theorem cell2926_ok : cell2926.linearCheck = true ∨ cell2926.check = true :=
  Or.inl (by decide +kernel)

def cell2927 : QuadraticCell :=
  ⟨96, ![2, 20, 62, 64, 85], ![15, 123, 375, 387, 513], 3272493/10^8, 227106182/10^8⟩
theorem cell2927_ok : cell2927.linearCheck = true ∨ cell2927.check = true :=
  Or.inl (by decide +kernel)

def cell2928 : QuadraticCell :=
  ⟨96, ![2, 20, 64, 67, 86], ![15, 123, 387, 405, 519], 3272493/10^8, 260380787/10^8⟩
theorem cell2928_ok : cell2928.linearCheck = true ∨ cell2928.check = true :=
  Or.inr (by decide +kernel)

def cell2929 : QuadraticCell :=
  ⟨96, ![2, 20, 64, 67, 87], ![15, 123, 387, 405, 525], 3272493/10^8, 260940480/10^8⟩
theorem cell2929_ok : cell2929.linearCheck = true ∨ cell2929.check = true :=
  Or.inr (by decide +kernel)

def cell2930 : QuadraticCell :=
  ⟨96, ![2, 20, 65, 66, 86], ![15, 123, 393, 399, 519], 3272493/10^8, 260487385/10^8⟩
theorem cell2930_ok : cell2930.linearCheck = true ∨ cell2930.check = true :=
  Or.inr (by decide +kernel)

def cell2931 : QuadraticCell :=
  ⟨96, ![2, 20, 65, 66, 87], ![15, 123, 393, 399, 525], 3272493/10^8, 261025804/10^8⟩
theorem cell2931_ok : cell2931.linearCheck = true ∨ cell2931.check = true :=
  Or.inr (by decide +kernel)

def cell2932 : QuadraticCell :=
  ⟨96, ![2, 20, 65, 67, 86], ![15, 123, 393, 405, 519], 3272493/10^8, 266913951/10^8⟩
theorem cell2932_ok : cell2932.linearCheck = true ∨ cell2932.check = true :=
  Or.inl (by decide +kernel)

def cell2933 : QuadraticCell :=
  ⟨96, ![2, 20, 65, 67, 87], ![15, 123, 393, 405, 525], 3272493/10^8, 267480871/10^8⟩
theorem cell2933_ok : cell2933.linearCheck = true ∨ cell2933.check = true :=
  Or.inl (by decide +kernel)

def cell2934 : QuadraticCell :=
  ⟨96, ![2, 20, 66, 66, 86], ![15, 123, 399, 399, 519], 3272493/10^8, 266980199/10^8⟩
theorem cell2934_ok : cell2934.linearCheck = true ∨ cell2934.check = true :=
  Or.inl (by decide +kernel)

def cell2935 : QuadraticCell :=
  ⟨96, ![2, 20, 66, 66, 87], ![15, 123, 399, 399, 525], 3272493/10^8, 267536778/10^8⟩
theorem cell2935_ok : cell2935.linearCheck = true ∨ cell2935.check = true :=
  Or.inl (by decide +kernel)

def cell2936 : QuadraticCell :=
  ⟨96, ![2, 20, 66, 67, 86], ![15, 123, 399, 405, 519], 3272493/10^8, 273410435/10^8⟩
theorem cell2936_ok : cell2936.linearCheck = true ∨ cell2936.check = true :=
  Or.inl (by decide +kernel)

def cell2937 : QuadraticCell :=
  ⟨96, ![2, 20, 66, 67, 87], ![15, 123, 399, 405, 525], 3272493/10^8, 273994403/10^8⟩
theorem cell2937_ok : cell2937.linearCheck = true ∨ cell2937.check = true :=
  Or.inl (by decide +kernel)

def cell2938 : QuadraticCell :=
  ⟨96, ![2, 20, 67, 67, 86], ![15, 123, 405, 405, 519], 3272493/10^8, 279845936/10^8⟩
theorem cell2938_ok : cell2938.linearCheck = true ∨ cell2938.check = true :=
  Or.inl (by decide +kernel)

def cell2939 : QuadraticCell :=
  ⟨96, ![2, 20, 67, 67, 87], ![15, 123, 405, 405, 525], 3272493/10^8, 280456024/10^8⟩
theorem cell2939_ok : cell2939.linearCheck = true ∨ cell2939.check = true :=
  Or.inl (by decide +kernel)

def cell2940 : QuadraticCell :=
  ⟨96, ![2, 21, 30, 32, 52], ![15, 129, 183, 195, 315], 3272493/10^8, 263139754/10^8⟩
theorem cell2940_ok : cell2940.linearCheck = true ∨ cell2940.check = true :=
  Or.inl (by decide +kernel)

def cell2941 : QuadraticCell :=
  ⟨96, ![2, 21, 30, 32, 53], ![15, 129, 183, 195, 321], 3272493/10^8, 257186991/10^8⟩
theorem cell2941_ok : cell2941.linearCheck = true ∨ cell2941.check = true :=
  Or.inr (by decide +kernel)

def cell2942 : QuadraticCell :=
  ⟨96, ![2, 21, 30, 33, 52], ![15, 129, 183, 201, 315], 3272493/10^8, 259049772/10^8⟩
theorem cell2942_ok : cell2942.linearCheck = true ∨ cell2942.check = true :=
  Or.inr (by decide +kernel)

def cell2943 : QuadraticCell :=
  ⟨96, ![2, 21, 31, 32, 52], ![15, 129, 189, 195, 315], 3272493/10^8, 259756744/10^8⟩
theorem cell2943_ok : cell2943.linearCheck = true ∨ cell2943.check = true :=
  Or.inr (by decide +kernel)

def cell2944 : QuadraticCell :=
  ⟨96, ![2, 21, 32, 34, 50], ![15, 129, 195, 207, 303], 3272493/10^8, 260885600/10^8⟩
theorem cell2944_ok : cell2944.linearCheck = true ∨ cell2944.check = true :=
  Or.inr (by decide +kernel)

def cell2945 : QuadraticCell :=
  ⟨96, ![2, 21, 32, 34, 55], ![15, 129, 195, 207, 333], 3272493/10^8, 230275695/10^8⟩
theorem cell2945_ok : cell2945.linearCheck = true ∨ cell2945.check = true :=
  Or.inr (by decide +kernel)

def cell2946 : QuadraticCell :=
  ⟨96, ![2, 21, 32, 35, 54], ![15, 129, 195, 213, 327], 3272493/10^8, 231605558/10^8⟩
theorem cell2946_ok : cell2946.linearCheck = true ∨ cell2946.check = true :=
  Or.inr (by decide +kernel)

def cell2947 : QuadraticCell :=
  ⟨96, ![2, 21, 32, 35, 55], ![15, 129, 195, 213, 333], 3272493/10^8, 225790182/10^8⟩
theorem cell2947_ok : cell2947.linearCheck = true ∨ cell2947.check = true :=
  Or.inl (by decide +kernel)

def cell2948 : QuadraticCell :=
  ⟨96, ![2, 21, 33, 33, 55], ![15, 129, 201, 201, 333], 3272493/10^8, 230612168/10^8⟩
theorem cell2948_ok : cell2948.linearCheck = true ∨ cell2948.check = true :=
  Or.inr (by decide +kernel)

def cell2949 : QuadraticCell :=
  ⟨96, ![2, 21, 33, 34, 50], ![15, 129, 201, 207, 303], 3272493/10^8, 257306665/10^8⟩
theorem cell2949_ok : cell2949.linearCheck = true ∨ cell2949.check = true :=
  Or.inr (by decide +kernel)

def cell2950 : QuadraticCell :=
  ⟨96, ![2, 21, 33, 34, 54], ![15, 129, 201, 207, 327], 3272493/10^8, 232279124/10^8⟩
theorem cell2950_ok : cell2950.linearCheck = true ∨ cell2950.check = true :=
  Or.inr (by decide +kernel)

def cell2951 : QuadraticCell :=
  ⟨96, ![2, 21, 33, 34, 55], ![15, 129, 201, 207, 333], 3272493/10^8, 226456785/10^8⟩
theorem cell2951_ok : cell2951.linearCheck = true ∨ cell2951.check = true :=
  Or.inl (by decide +kernel)

def cell2952 : QuadraticCell :=
  ⟨96, ![2, 21, 33, 35, 54], ![15, 129, 201, 213, 327], 3272493/10^8, 227970713/10^8⟩
theorem cell2952_ok : cell2952.linearCheck = true ∨ cell2952.check = true :=
  Or.inl (by decide +kernel)

def cell2953 : QuadraticCell :=
  ⟨96, ![2, 21, 33, 35, 55], ![15, 129, 201, 213, 333], 3272493/10^8, 222085335/10^8⟩
theorem cell2953_ok : cell2953.linearCheck = true ∨ cell2953.check = true :=
  Or.inl (by decide +kernel)

def cell2954 : QuadraticCell :=
  ⟨96, ![2, 21, 34, 34, 54], ![15, 129, 207, 207, 327], 3272493/10^8, 228305126/10^8⟩
theorem cell2954_ok : cell2954.linearCheck = true ∨ cell2954.check = true :=
  Or.inl (by decide +kernel)

def cell2955 : QuadraticCell :=
  ⟨96, ![2, 21, 34, 34, 55], ![15, 129, 207, 207, 333], 3272493/10^8, 222416327/10^8⟩
theorem cell2955_ok : cell2955.linearCheck = true ∨ cell2955.check = true :=
  Or.inl (by decide +kernel)

def cell2956 : QuadraticCell :=
  ⟨96, ![2, 21, 34, 35, 54], ![15, 129, 207, 213, 327], 3272493/10^8, 224111010/10^8⟩
theorem cell2956_ok : cell2956.linearCheck = true ∨ cell2956.check = true :=
  Or.inl (by decide +kernel)

def cell2957 : QuadraticCell :=
  ⟨96, ![2, 21, 34, 35, 55], ![15, 129, 207, 213, 333], 3272493/10^8, 218159810/10^8⟩
theorem cell2957_ok : cell2957.linearCheck = true ∨ cell2957.check = true :=
  Or.inl (by decide +kernel)

def cell2958 : QuadraticCell :=
  ⟨96, ![2, 21, 35, 35, 54], ![15, 129, 213, 213, 327], 3272493/10^8, 220031593/10^8⟩
theorem cell2958_ok : cell2958.linearCheck = true ∨ cell2958.check = true :=
  Or.inl (by decide +kernel)

def cell2959 : QuadraticCell :=
  ⟨96, ![2, 21, 35, 35, 55], ![15, 129, 213, 213, 333], 3272493/10^8, 214018752/10^8⟩
theorem cell2959_ok : cell2959.linearCheck = true ∨ cell2959.check = true :=
  Or.inl (by decide +kernel)

def cell2960 : QuadraticCell :=
  ⟨96, ![2, 21, 62, 64, 84], ![15, 129, 375, 387, 507], 3272493/10^8, 220058088/10^8⟩
theorem cell2960_ok : cell2960.linearCheck = true ∨ cell2960.check = true :=
  Or.inl (by decide +kernel)

def cell2961 : QuadraticCell :=
  ⟨96, ![2, 21, 62, 64, 85], ![15, 129, 375, 387, 513], 3272493/10^8, 220985398/10^8⟩
theorem cell2961_ok : cell2961.linearCheck = true ∨ cell2961.check = true :=
  Or.inl (by decide +kernel)

def cell2962 : QuadraticCell :=
  ⟨96, ![2, 21, 62, 65, 84], ![15, 129, 375, 393, 507], 3272493/10^8, 226544660/10^8⟩
theorem cell2962_ok : cell2962.linearCheck = true ∨ cell2962.check = true :=
  Or.inl (by decide +kernel)

def cell2963 : QuadraticCell :=
  ⟨96, ![2, 21, 62, 65, 85], ![15, 129, 375, 393, 513], 3272493/10^8, 227494249/10^8⟩
theorem cell2963_ok : cell2963.linearCheck = true ∨ cell2963.check = true :=
  Or.inl (by decide +kernel)

def cell2964 : QuadraticCell :=
  ⟨96, ![2, 21, 63, 64, 84], ![15, 129, 381, 387, 507], 3272493/10^8, 226601868/10^8⟩
theorem cell2964_ok : cell2964.linearCheck = true ∨ cell2964.check = true :=
  Or.inl (by decide +kernel)

def cell2965 : QuadraticCell :=
  ⟨96, ![2, 21, 63, 64, 85], ![15, 129, 381, 387, 513], 3272493/10^8, 227527074/10^8⟩
theorem cell2965_ok : cell2965.linearCheck = true ∨ cell2965.check = true :=
  Or.inl (by decide +kernel)

def cell2966 : QuadraticCell :=
  ⟨96, ![2, 21, 65, 67, 86], ![15, 129, 393, 405, 519], 3272493/10^8, 260706593/10^8⟩
theorem cell2966_ok : cell2966.linearCheck = true ∨ cell2966.check = true :=
  Or.inr (by decide +kernel)

def cell2967 : QuadraticCell :=
  ⟨96, ![2, 21, 65, 67, 87], ![15, 129, 393, 405, 525], 3272493/10^8, 261224256/10^8⟩
theorem cell2967_ok : cell2967.linearCheck = true ∨ cell2967.check = true :=
  Or.inr (by decide +kernel)

def cell2968 : QuadraticCell :=
  ⟨96, ![2, 21, 66, 66, 86], ![15, 129, 399, 399, 519], 3272493/10^8, 260776168/10^8⟩
theorem cell2968_ok : cell2968.linearCheck = true ∨ cell2968.check = true :=
  Or.inr (by decide +kernel)

def cell2969 : QuadraticCell :=
  ⟨96, ![2, 21, 66, 66, 87], ![15, 129, 399, 399, 525], 3272493/10^8, 261283249/10^8⟩
theorem cell2969_ok : cell2969.linearCheck = true ∨ cell2969.check = true :=
  Or.inr (by decide +kernel)

def cell2970 : QuadraticCell :=
  ⟨96, ![2, 21, 66, 67, 86], ![15, 129, 399, 405, 519], 3272493/10^8, 267196816/10^8⟩
theorem cell2970_ok : cell2970.linearCheck = true ∨ cell2970.check = true :=
  Or.inl (by decide +kernel)

def cell2971 : QuadraticCell :=
  ⟨96, ![2, 21, 66, 67, 87], ![15, 129, 399, 405, 525], 3272493/10^8, 267733134/10^8⟩
theorem cell2971_ok : cell2971.linearCheck = true ∨ cell2971.check = true :=
  Or.inl (by decide +kernel)

def cell2972 : QuadraticCell :=
  ⟨96, ![2, 21, 67, 67, 86], ![15, 129, 405, 405, 519], 3272493/10^8, 273623300/10^8⟩
theorem cell2972_ok : cell2972.linearCheck = true ∨ cell2972.check = true :=
  Or.inl (by decide +kernel)

def cell2973 : QuadraticCell :=
  ⟨96, ![2, 21, 67, 67, 87], ![15, 129, 405, 405, 525], 3272493/10^8, 274187471/10^8⟩
theorem cell2973_ok : cell2973.linearCheck = true ∨ cell2973.check = true :=
  Or.inl (by decide +kernel)

def cell2974 : QuadraticCell :=
  ⟨96, ![2, 22, 34, 34, 54], ![15, 135, 207, 207, 327], 3272493/10^8, 229336214/10^8⟩
theorem cell2974_ok : cell2974.linearCheck = true ∨ cell2974.check = true :=
  Or.inr (by decide +kernel)

def cell2975 : QuadraticCell :=
  ⟨96, ![2, 22, 34, 34, 55], ![15, 135, 207, 207, 333], 3272493/10^8, 223368105/10^8⟩
theorem cell2975_ok : cell2975.linearCheck = true ∨ cell2975.check = true :=
  Or.inl (by decide +kernel)

def cell2976 : QuadraticCell :=
  ⟨96, ![2, 22, 34, 35, 53], ![15, 135, 207, 213, 321], 3272493/10^8, 231489879/10^8⟩
theorem cell2976_ok : cell2976.linearCheck = true ∨ cell2976.check = true :=
  Or.inr (by decide +kernel)

def cell2977 : QuadraticCell :=
  ⟨96, ![2, 22, 34, 35, 54], ![15, 135, 207, 213, 327], 3272493/10^8, 225286665/10^8⟩
theorem cell2977_ok : cell2977.linearCheck = true ∨ cell2977.check = true :=
  Or.inl (by decide +kernel)

def cell2978 : QuadraticCell :=
  ⟨96, ![2, 22, 34, 35, 55], ![15, 135, 207, 213, 333], 3272493/10^8, 219258886/10^8⟩
theorem cell2978_ok : cell2978.linearCheck = true ∨ cell2978.check = true :=
  Or.inl (by decide +kernel)

def cell2979 : QuadraticCell :=
  ⟨96, ![2, 22, 35, 35, 53], ![15, 135, 213, 213, 321], 3272493/10^8, 227606372/10^8⟩
theorem cell2979_ok : cell2979.linearCheck = true ∨ cell2979.check = true :=
  Or.inl (by decide +kernel)

def cell2980 : QuadraticCell :=
  ⟨96, ![2, 22, 35, 35, 54], ![15, 135, 213, 213, 327], 3272493/10^8, 221356516/10^8⟩
theorem cell2980_ok : cell2980.linearCheck = true ∨ cell2980.check = true :=
  Or.inl (by decide +kernel)

def cell2981 : QuadraticCell :=
  ⟨96, ![2, 22, 35, 35, 55], ![15, 135, 213, 213, 333], 3272493/10^8, 215270181/10^8⟩
theorem cell2981_ok : cell2981.linearCheck = true ∨ cell2981.check = true :=
  Or.inl (by decide +kernel)

def cell2982 : QuadraticCell :=
  ⟨96, ![2, 22, 64, 64, 84], ![15, 135, 387, 387, 507], 3272493/10^8, 227284239/10^8⟩
theorem cell2982_ok : cell2982.linearCheck = true ∨ cell2982.check = true :=
  Or.inl (by decide +kernel)

def cell2983 : QuadraticCell :=
  ⟨96, ![2, 22, 64, 64, 85], ![15, 135, 387, 387, 513], 3272493/10^8, 228139027/10^8⟩
theorem cell2983_ok : cell2983.linearCheck = true ∨ cell2983.check = true :=
  Or.inl (by decide +kernel)

def cell2984 : QuadraticCell :=
  ⟨96, ![2, 22, 66, 67, 84], ![15, 135, 399, 405, 507], 3272493/10^8, 259408562/10^8⟩
theorem cell2984_ok : cell2984.linearCheck = true ∨ cell2984.check = true :=
  Or.inr (by decide +kernel)

def cell2985 : QuadraticCell :=
  ⟨96, ![2, 22, 66, 67, 85], ![15, 135, 399, 405, 513], 3272493/10^8, 260411707/10^8⟩
theorem cell2985_ok : cell2985.linearCheck = true ∨ cell2985.check = true :=
  Or.inr (by decide +kernel)

def cell2986 : QuadraticCell :=
  ⟨96, ![2, 22, 66, 67, 86], ![15, 135, 399, 405, 519], 3272493/10^8, 261151906/10^8⟩
theorem cell2986_ok : cell2986.linearCheck = true ∨ cell2986.check = true :=
  Or.inr (by decide +kernel)

def cell2987 : QuadraticCell :=
  ⟨96, ![2, 22, 66, 67, 87], ![15, 135, 399, 405, 525], 3272493/10^8, 261628232/10^8⟩
theorem cell2987_ok : cell2987.linearCheck = true ∨ cell2987.check = true :=
  Or.inl (by decide +kernel)

def cell2988 : QuadraticCell :=
  ⟨96, ![2, 22, 67, 67, 84], ![15, 135, 405, 405, 507], 3272493/10^8, 265751902/10^8⟩
theorem cell2988_ok : cell2988.linearCheck = true ∨ cell2988.check = true :=
  Or.inl (by decide +kernel)

def cell2989 : QuadraticCell :=
  ⟨96, ![2, 22, 67, 67, 85], ![15, 135, 405, 405, 513], 3272493/10^8, 266792620/10^8⟩
theorem cell2989_ok : cell2989.linearCheck = true ∨ cell2989.check = true :=
  Or.inl (by decide +kernel)

def cell2990 : QuadraticCell :=
  ⟨96, ![2, 22, 67, 67, 86], ![15, 135, 405, 405, 519], 3272493/10^8, 267566613/10^8⟩
theorem cell2990_ok : cell2990.linearCheck = true ∨ cell2990.check = true :=
  Or.inl (by decide +kernel)

def cell2991 : QuadraticCell :=
  ⟨96, ![2, 22, 67, 67, 87], ![15, 135, 405, 405, 525], 3272493/10^8, 268072886/10^8⟩
theorem cell2991_ok : cell2991.linearCheck = true ∨ cell2991.check = true :=
  Or.inl (by decide +kernel)

def cell2992 : QuadraticCell :=
  ⟨96, ![2, 23, 34, 34, 54], ![15, 141, 207, 207, 327], 3272493/10^8, 230126292/10^8⟩
theorem cell2992_ok : cell2992.linearCheck = true ∨ cell2992.check = true :=
  Or.inr (by decide +kernel)

def cell2993 : QuadraticCell :=
  ⟨96, ![2, 23, 34, 34, 55], ![15, 141, 207, 207, 333], 3272493/10^8, 224083691/10^8⟩
theorem cell2993_ok : cell2993.linearCheck = true ∨ cell2993.check = true :=
  Or.inl (by decide +kernel)

def cell2994 : QuadraticCell :=
  ⟨96, ![2, 23, 34, 35, 53], ![15, 141, 207, 213, 321], 3272493/10^8, 232484437/10^8⟩
theorem cell2994_ok : cell2994.linearCheck = true ∨ cell2994.check = true :=
  Or.inr (by decide +kernel)

def cell2995 : QuadraticCell :=
  ⟨96, ![2, 23, 34, 35, 54], ![15, 141, 207, 213, 327], 3272493/10^8, 226224782/10^8⟩
theorem cell2995_ok : cell2995.linearCheck = true ∨ cell2995.check = true :=
  Or.inl (by decide +kernel)

def cell2996 : QuadraticCell :=
  ⟨96, ![2, 23, 34, 35, 55], ![15, 141, 207, 213, 333], 3272493/10^8, 220125437/10^8⟩
theorem cell2996_ok : cell2996.linearCheck = true ∨ cell2996.check = true :=
  Or.inl (by decide +kernel)

def cell2997 : QuadraticCell :=
  ⟨96, ![2, 23, 35, 35, 53], ![15, 141, 213, 213, 321], 3272493/10^8, 228750233/10^8⟩
theorem cell2997_ok : cell2997.linearCheck = true ∨ cell2997.check = true :=
  Or.inr (by decide +kernel)

def cell2998 : QuadraticCell :=
  ⟨96, ![2, 23, 35, 35, 54], ![15, 141, 213, 213, 327], 3272493/10^8, 222447379/10^8⟩
theorem cell2998_ok : cell2998.linearCheck = true ∨ cell2998.check = true :=
  Or.inl (by decide +kernel)

def cell2999 : QuadraticCell :=
  ⟨96, ![2, 23, 35, 35, 55], ![15, 141, 213, 213, 333], 3272493/10^8, 216292761/10^8⟩
theorem cell2999_ok : cell2999.linearCheck = true ∨ cell2999.check = true :=
  Or.inl (by decide +kernel)

def cell3000 : QuadraticCell :=
  ⟨96, ![2, 23, 64, 64, 84], ![15, 141, 387, 387, 507], 3272493/10^8, 221689362/10^8⟩
theorem cell3000_ok : cell3000.linearCheck = true ∨ cell3000.check = true :=
  Or.inl (by decide +kernel)

def cell3001 : QuadraticCell :=
  ⟨96, ![2, 23, 64, 64, 85], ![15, 141, 387, 387, 513], 3272493/10^8, 222448483/10^8⟩
theorem cell3001_ok : cell3001.linearCheck = true ∨ cell3001.check = true :=
  Or.inl (by decide +kernel)

def cell3002 : QuadraticCell :=
  ⟨96, ![2, 23, 64, 65, 84], ![15, 141, 387, 393, 507], 3272493/10^8, 228151797/10^8⟩
theorem cell3002_ok : cell3002.linearCheck = true ∨ cell3002.check = true :=
  Or.inl (by decide +kernel)

def cell3003 : QuadraticCell :=
  ⟨96, ![2, 23, 64, 65, 85], ![15, 141, 387, 393, 513], 3272493/10^8, 228937902/10^8⟩
theorem cell3003_ok : cell3003.linearCheck = true ∨ cell3003.check = true :=
  Or.inr (by decide +kernel)

def cell3004 : QuadraticCell :=
  ⟨96, ![2, 23, 67, 67, 84], ![15, 141, 405, 405, 507], 3272493/10^8, 260050434/10^8⟩
theorem cell3004_ok : cell3004.linearCheck = true ∨ cell3004.check = true :=
  Or.inr (by decide +kernel)

def cell3005 : QuadraticCell :=
  ⟨96, ![2, 23, 67, 67, 85], ![15, 141, 405, 405, 513], 3272493/10^8, 261014024/10^8⟩
theorem cell3005_ok : cell3005.linearCheck = true ∨ cell3005.check = true :=
  Or.inr (by decide +kernel)

def cell3006 : QuadraticCell :=
  ⟨96, ![2, 23, 67, 67, 86], ![15, 141, 405, 405, 519], 3272493/10^8, 261714215/10^8⟩
theorem cell3006_ok : cell3006.linearCheck = true ∨ cell3006.check = true :=
  Or.inl (by decide +kernel)

def cell3007 : QuadraticCell :=
  ⟨96, ![2, 23, 67, 67, 87], ![15, 141, 405, 405, 525], 3272493/10^8, 262150126/10^8⟩
theorem cell3007_ok : cell3007.linearCheck = true ∨ cell3007.check = true :=
  Or.inl (by decide +kernel)

def cell3008 : QuadraticCell :=
  ⟨96, ![2, 30, 30, 42, 44], ![15, 183, 183, 255, 267], 3272493/10^8, 267098656/10^8⟩
theorem cell3008_ok : cell3008.linearCheck = true ∨ cell3008.check = true :=
  Or.inl (by decide +kernel)

def cell3009 : QuadraticCell :=
  ⟨96, ![2, 30, 30, 42, 45], ![15, 183, 183, 255, 273], 3272493/10^8, 261313057/10^8⟩
theorem cell3009_ok : cell3009.linearCheck = true ∨ cell3009.check = true :=
  Or.inl (by decide +kernel)

def cell3010 : QuadraticCell :=
  ⟨96, ![2, 30, 30, 43, 44], ![15, 183, 183, 261, 267], 3272493/10^8, 261766881/10^8⟩
theorem cell3010_ok : cell3010.linearCheck = true ∨ cell3010.check = true :=
  Or.inl (by decide +kernel)

def cell3011 : QuadraticCell :=
  ⟨96, ![2, 30, 30, 43, 45], ![15, 183, 183, 261, 273], 3272493/10^8, 256026623/10^8⟩
theorem cell3011_ok : cell3011.linearCheck = true ∨ cell3011.check = true :=
  Or.inr (by decide +kernel)

def cell3012 : QuadraticCell :=
  ⟨96, ![2, 30, 30, 84, 84], ![15, 183, 183, 507, 507], 3272493/10^8, 269270275/10^8⟩
theorem cell3012_ok : cell3012.linearCheck = true ∨ cell3012.check = true :=
  Or.inl (by decide +kernel)

def cell3013 : QuadraticCell :=
  ⟨96, ![2, 30, 30, 84, 85], ![15, 183, 183, 507, 513], 3272493/10^8, 274624373/10^8⟩
theorem cell3013_ok : cell3013.linearCheck = true ∨ cell3013.check = true :=
  Or.inl (by decide +kernel)

def cell3014 : QuadraticCell :=
  ⟨96, ![2, 30, 30, 85, 85], ![15, 183, 183, 513, 513], 3272493/10^8, 280029025/10^8⟩
theorem cell3014_ok : cell3014.linearCheck = true ∨ cell3014.check = true :=
  Or.inl (by decide +kernel)

def cell3015 : QuadraticCell :=
  ⟨96, ![2, 30, 31, 42, 44], ![15, 183, 189, 255, 267], 3272493/10^8, 266043260/10^8⟩
theorem cell3015_ok : cell3015.linearCheck = true ∨ cell3015.check = true :=
  Or.inl (by decide +kernel)

def cell3016 : QuadraticCell :=
  ⟨96, ![2, 30, 31, 42, 45], ![15, 183, 189, 255, 273], 3272493/10^8, 260334350/10^8⟩
theorem cell3016_ok : cell3016.linearCheck = true ∨ cell3016.check = true :=
  Or.inr (by decide +kernel)

def cell3017 : QuadraticCell :=
  ⟨96, ![2, 30, 31, 43, 44], ![15, 183, 189, 261, 267], 3272493/10^8, 260806025/10^8⟩
theorem cell3017_ok : cell3017.linearCheck = true ∨ cell3017.check = true :=
  Or.inr (by decide +kernel)

def cell3018 : QuadraticCell :=
  ⟨96, ![2, 30, 31, 84, 84], ![15, 183, 189, 507, 507], 3272493/10^8, 262898141/10^8⟩
theorem cell3018_ok : cell3018.linearCheck = true ∨ cell3018.check = true :=
  Or.inl (by decide +kernel)

def cell3019 : QuadraticCell :=
  ⟨96, ![2, 30, 31, 84, 85], ![15, 183, 189, 507, 513], 3272493/10^8, 268231941/10^8⟩
theorem cell3019_ok : cell3019.linearCheck = true ∨ cell3019.check = true :=
  Or.inl (by decide +kernel)

def cell3020 : QuadraticCell :=
  ⟨96, ![2, 30, 31, 85, 85], ![15, 183, 189, 513, 513], 3272493/10^8, 273618272/10^8⟩
theorem cell3020_ok : cell3020.linearCheck = true ∨ cell3020.check = true :=
  Or.inl (by decide +kernel)

def cell3021 : QuadraticCell :=
  ⟨96, ![2, 31, 31, 42, 44], ![15, 189, 189, 255, 267], 3272493/10^8, 265145212/10^8⟩
theorem cell3021_ok : cell3021.linearCheck = true ∨ cell3021.check = true :=
  Or.inl (by decide +kernel)

def cell3022 : QuadraticCell :=
  ⟨96, ![2, 31, 31, 42, 45], ![15, 189, 189, 255, 273], 3272493/10^8, 259517008/10^8⟩
theorem cell3022_ok : cell3022.linearCheck = true ∨ cell3022.check = true :=
  Or.inr (by decide +kernel)

def cell3023 : QuadraticCell :=
  ⟨96, ![2, 31, 31, 43, 44], ![15, 189, 189, 261, 267], 3272493/10^8, 260006363/10^8⟩
theorem cell3023_ok : cell3023.linearCheck = true ∨ cell3023.check = true :=
  Or.inr (by decide +kernel)

def cell3024 : QuadraticCell :=
  ⟨96, ![2, 31, 31, 84, 85], ![15, 189, 189, 507, 513], 3272493/10^8, 261846989/10^8⟩
theorem cell3024_ok : cell3024.linearCheck = true ∨ cell3024.check = true :=
  Or.inl (by decide +kernel)

def cell3025 : QuadraticCell :=
  ⟨96, ![2, 31, 31, 85, 85], ![15, 189, 189, 513, 513], 3272493/10^8, 267213971/10^8⟩
theorem cell3025_ok : cell3025.linearCheck = true ∨ cell3025.check = true :=
  Or.inl (by decide +kernel)

def cell3026 : QuadraticCell :=
  ⟨96, ![2, 32, 32, 46, 46], ![15, 195, 195, 279, 279], 3272493/10^8, 231428839/10^8⟩
theorem cell3026_ok : cell3026.linearCheck = true ∨ cell3026.check = true :=
  Or.inr (by decide +kernel)

def cell3027 : QuadraticCell :=
  ⟨96, ![2, 32, 32, 46, 47], ![15, 195, 195, 279, 285], 3272493/10^8, 225845194/10^8⟩
theorem cell3027_ok : cell3027.linearCheck = true ∨ cell3027.check = true :=
  Or.inl (by decide +kernel)

def cell3028 : QuadraticCell :=
  ⟨96, ![2, 32, 32, 47, 47], ![15, 195, 195, 285, 285], 3272493/10^8, 220314410/10^8⟩
theorem cell3028_ok : cell3028.linearCheck = true ∨ cell3028.check = true :=
  Or.inl (by decide +kernel)

def cell3029 : QuadraticCell :=
  ⟨96, ![2, 32, 33, 46, 46], ![15, 195, 201, 279, 279], 3272493/10^8, 230780327/10^8⟩
theorem cell3029_ok : cell3029.linearCheck = true ∨ cell3029.check = true :=
  Or.inr (by decide +kernel)

def cell3030 : QuadraticCell :=
  ⟨96, ![2, 32, 33, 46, 47], ![15, 195, 201, 279, 285], 3272493/10^8, 225296338/10^8⟩
theorem cell3030_ok : cell3030.linearCheck = true ∨ cell3030.check = true :=
  Or.inl (by decide +kernel)

def cell3031 : QuadraticCell :=
  ⟨96, ![2, 32, 33, 47, 47], ![15, 195, 201, 285, 285], 3272493/10^8, 219870333/10^8⟩
theorem cell3031_ok : cell3031.linearCheck = true ∨ cell3031.check = true :=
  Or.inl (by decide +kernel)

def cell3032 : QuadraticCell :=
  ⟨96, ![2, 32, 34, 82, 84], ![15, 195, 207, 495, 507], 3272493/10^8, 221295808/10^8⟩
theorem cell3032_ok : cell3032.linearCheck = true ∨ cell3032.check = true :=
  Or.inl (by decide +kernel)

def cell3033 : QuadraticCell :=
  ⟨96, ![2, 32, 34, 82, 85], ![15, 195, 207, 495, 513], 3272493/10^8, 226332419/10^8⟩
theorem cell3033_ok : cell3033.linearCheck = true ∨ cell3033.check = true :=
  Or.inl (by decide +kernel)

def cell3034 : QuadraticCell :=
  ⟨96, ![2, 32, 34, 83, 84], ![15, 195, 207, 501, 507], 3272493/10^8, 226829262/10^8⟩
theorem cell3034_ok : cell3034.linearCheck = true ∨ cell3034.check = true :=
  Or.inl (by decide +kernel)

def cell3035 : QuadraticCell :=
  ⟨96, ![2, 32, 34, 83, 85], ![15, 195, 207, 501, 513], 3272493/10^8, 231928768/10^8⟩
theorem cell3035_ok : cell3035.linearCheck = true ∨ cell3035.check = true :=
  Or.inr (by decide +kernel)

def cell3036 : QuadraticCell :=
  ⟨96, ![2, 32, 35, 82, 84], ![15, 195, 213, 495, 507], 3272493/10^8, 215818901/10^8⟩
theorem cell3036_ok : cell3036.linearCheck = true ∨ cell3036.check = true :=
  Or.inl (by decide +kernel)

def cell3037 : QuadraticCell :=
  ⟨96, ![2, 32, 35, 82, 85], ![15, 195, 213, 495, 513], 3272493/10^8, 220788172/10^8⟩
theorem cell3037_ok : cell3037.linearCheck = true ∨ cell3037.check = true :=
  Or.inl (by decide +kernel)

def cell3038 : QuadraticCell :=
  ⟨96, ![2, 32, 35, 83, 84], ![15, 195, 213, 501, 507], 3272493/10^8, 221295808/10^8⟩
theorem cell3038_ok : cell3038.linearCheck = true ∨ cell3038.check = true :=
  Or.inl (by decide +kernel)

def cell3039 : QuadraticCell :=
  ⟨96, ![2, 32, 35, 83, 85], ![15, 195, 213, 501, 513], 3272493/10^8, 226332419/10^8⟩
theorem cell3039_ok : cell3039.linearCheck = true ∨ cell3039.check = true :=
  Or.inl (by decide +kernel)

def cell3040 : QuadraticCell :=
  ⟨96, ![2, 33, 33, 46, 46], ![15, 201, 201, 279, 279], 3272493/10^8, 230315988/10^8⟩
theorem cell3040_ok : cell3040.linearCheck = true ∨ cell3040.check = true :=
  Or.inr (by decide +kernel)

def cell3041 : QuadraticCell :=
  ⟨96, ![2, 33, 33, 46, 47], ![15, 201, 201, 279, 285], 3272493/10^8, 224936593/10^8⟩
theorem cell3041_ok : cell3041.linearCheck = true ∨ cell3041.check = true :=
  Or.inl (by decide +kernel)

def cell3042 : QuadraticCell :=
  ⟨96, ![2, 33, 33, 47, 47], ![15, 201, 201, 285, 285], 3272493/10^8, 219620424/10^8⟩
theorem cell3042_ok : cell3042.linearCheck = true ∨ cell3042.check = true :=
  Or.inl (by decide +kernel)

def cell3043 : QuadraticCell :=
  ⟨96, ![2, 33, 33, 84, 84], ![15, 201, 201, 507, 507], 3272493/10^8, 232000880/10^8⟩
theorem cell3043_ok : cell3043.linearCheck = true ∨ cell3043.check = true :=
  Or.inr (by decide +kernel)

def cell3044 : QuadraticCell :=
  ⟨96, ![2, 33, 34, 82, 84], ![15, 201, 207, 495, 507], 3272493/10^8, 215393461/10^8⟩
theorem cell3044_ok : cell3044.linearCheck = true ∨ cell3044.check = true :=
  Or.inl (by decide +kernel)

def cell3045 : QuadraticCell :=
  ⟨96, ![2, 33, 34, 82, 85], ![15, 201, 207, 495, 513], 3272493/10^8, 220377285/10^8⟩
theorem cell3045_ok : cell3045.linearCheck = true ∨ cell3045.check = true :=
  Or.inl (by decide +kernel)

def cell3046 : QuadraticCell :=
  ⟨96, ![2, 33, 34, 83, 84], ![15, 201, 207, 501, 507], 3272493/10^8, 220882576/10^8⟩
theorem cell3046_ok : cell3046.linearCheck = true ∨ cell3046.check = true :=
  Or.inl (by decide +kernel)

def cell3047 : QuadraticCell :=
  ⟨96, ![2, 33, 34, 83, 85], ![15, 201, 207, 501, 513], 3272493/10^8, 225933236/10^8⟩
theorem cell3047_ok : cell3047.linearCheck = true ∨ cell3047.check = true :=
  Or.inl (by decide +kernel)

def cell3048 : QuadraticCell :=
  ⟨96, ![2, 33, 35, 82, 84], ![15, 201, 213, 495, 507], 3272493/10^8, 209964800/10^8⟩
theorem cell3048_ok : cell3048.linearCheck = true ∨ cell3048.check = true :=
  Or.inl (by decide +kernel)

def cell3049 : QuadraticCell :=
  ⟨96, ![2, 33, 35, 82, 85], ![15, 201, 213, 495, 513], 3272493/10^8, 214876967/10^8⟩
theorem cell3049_ok : cell3049.linearCheck = true ∨ cell3049.check = true :=
  Or.inl (by decide +kernel)

def cell3050 : QuadraticCell :=
  ⟨96, ![2, 33, 35, 83, 84], ![15, 201, 213, 501, 507], 3272493/10^8, 215393461/10^8⟩
theorem cell3050_ok : cell3050.linearCheck = true ∨ cell3050.check = true :=
  Or.inl (by decide +kernel)

def cell3051 : QuadraticCell :=
  ⟨96, ![2, 33, 35, 83, 85], ![15, 201, 213, 501, 513], 3272493/10^8, 220377285/10^8⟩
theorem cell3051_ok : cell3051.linearCheck = true ∨ cell3051.check = true :=
  Or.inl (by decide +kernel)

def cell3052 : QuadraticCell :=
  ⟨96, ![2, 34, 34, 44, 47], ![15, 207, 207, 267, 285], 3272493/10^8, 233496636/10^8⟩
theorem cell3052_ok : cell3052.linearCheck = true ∨ cell3052.check = true :=
  Or.inr (by decide +kernel)

def cell3053 : QuadraticCell :=
  ⟨96, ![2, 34, 34, 45, 46], ![15, 207, 207, 273, 279], 3272493/10^8, 234048065/10^8⟩
theorem cell3053_ok : cell3053.linearCheck = true ∨ cell3053.check = true :=
  Or.inr (by decide +kernel)

def cell3054 : QuadraticCell :=
  ⟨96, ![2, 34, 34, 45, 47], ![15, 207, 207, 273, 285], 3272493/10^8, 228816499/10^8⟩
theorem cell3054_ok : cell3054.linearCheck = true ∨ cell3054.check = true :=
  Or.inr (by decide +kernel)

def cell3055 : QuadraticCell :=
  ⟨96, ![2, 34, 34, 46, 46], ![15, 207, 207, 279, 279], 3272493/10^8, 229087877/10^8⟩
theorem cell3055_ok : cell3055.linearCheck = true ∨ cell3055.check = true :=
  Or.inr (by decide +kernel)

def cell3056 : QuadraticCell :=
  ⟨96, ![2, 34, 34, 46, 47], ![15, 207, 207, 279, 285], 3272493/10^8, 223931259/10^8⟩
theorem cell3056_ok : cell3056.linearCheck = true ∨ cell3056.check = true :=
  Or.inl (by decide +kernel)

def cell3057 : QuadraticCell :=
  ⟨96, ![2, 34, 34, 47, 47], ![15, 207, 207, 285, 285], 3272493/10^8, 218848819/10^8⟩
theorem cell3057_ok : cell3057.linearCheck = true ∨ cell3057.check = true :=
  Or.inl (by decide +kernel)

def cell3058 : QuadraticCell :=
  ⟨96, ![2, 34, 34, 84, 86], ![15, 207, 207, 507, 519], 3272493/10^8, 230353607/10^8⟩
theorem cell3058_ok : cell3058.linearCheck = true ∨ cell3058.check = true :=
  Or.inr (by decide +kernel)

def cell3059 : QuadraticCell :=
  ⟨96, ![2, 34, 35, 44, 47], ![15, 207, 213, 267, 285], 3272493/10^8, 232594104/10^8⟩
theorem cell3059_ok : cell3059.linearCheck = true ∨ cell3059.check = true :=
  Or.inr (by decide +kernel)

def cell3060 : QuadraticCell :=
  ⟨96, ![2, 34, 35, 45, 46], ![15, 207, 213, 273, 279], 3272493/10^8, 233163508/10^8⟩
theorem cell3060_ok : cell3060.linearCheck = true ∨ cell3060.check = true :=
  Or.inr (by decide +kernel)

def cell3061 : QuadraticCell :=
  ⟨96, ![2, 34, 35, 45, 47], ![15, 207, 213, 273, 285], 3272493/10^8, 228044456/10^8⟩
theorem cell3061_ok : cell3061.linearCheck = true ∨ cell3061.check = true :=
  Or.inl (by decide +kernel)

def cell3062 : QuadraticCell :=
  ⟨96, ![2, 34, 35, 46, 46], ![15, 207, 213, 279, 279], 3272493/10^8, 228325141/10^8⟩
theorem cell3062_ok : cell3062.linearCheck = true ∨ cell3062.check = true :=
  Or.inl (by decide +kernel)

def cell3063 : QuadraticCell :=
  ⟨96, ![2, 34, 35, 46, 47], ![15, 207, 213, 279, 285], 3272493/10^8, 223286547/10^8⟩
theorem cell3063_ok : cell3063.linearCheck = true ∨ cell3063.check = true :=
  Or.inl (by decide +kernel)

def cell3064 : QuadraticCell :=
  ⟨96, ![2, 34, 35, 47, 47], ![15, 207, 213, 285, 285], 3272493/10^8, 218327821/10^8⟩
theorem cell3064_ok : cell3064.linearCheck = true ∨ cell3064.check = true :=
  Or.inl (by decide +kernel)

def cell3065 : QuadraticCell :=
  ⟨96, ![2, 34, 35, 84, 86], ![15, 207, 213, 507, 519], 3272493/10^8, 224720065/10^8⟩
theorem cell3065_ok : cell3065.linearCheck = true ∨ cell3065.check = true :=
  Or.inl (by decide +kernel)

def cell3066 : QuadraticCell :=
  ⟨96, ![2, 34, 35, 84, 87], ![15, 207, 213, 507, 525], 3272493/10^8, 229313736/10^8⟩
theorem cell3066_ok : cell3066.linearCheck = true ∨ cell3066.check = true :=
  Or.inr (by decide +kernel)

def cell3067 : QuadraticCell :=
  ⟨96, ![2, 34, 35, 85, 86], ![15, 207, 213, 513, 519], 3272493/10^8, 229877091/10^8⟩
theorem cell3067_ok : cell3067.linearCheck = true ∨ cell3067.check = true :=
  Or.inr (by decide +kernel)

def cell3068 : QuadraticCell :=
  ⟨96, ![2, 35, 35, 44, 47], ![15, 213, 213, 267, 285], 3272493/10^8, 231872807/10^8⟩
theorem cell3068_ok : cell3068.linearCheck = true ∨ cell3068.check = true :=
  Or.inr (by decide +kernel)

def cell3069 : QuadraticCell :=
  ⟨96, ![2, 35, 35, 45, 46], ![15, 213, 213, 273, 279], 3272493/10^8, 232459865/10^8⟩
theorem cell3069_ok : cell3069.linearCheck = true ∨ cell3069.check = true :=
  Or.inr (by decide +kernel)

def cell3070 : QuadraticCell :=
  ⟨96, ![2, 35, 35, 45, 47], ![15, 213, 213, 273, 285], 3272493/10^8, 227458129/10^8⟩
theorem cell3070_ok : cell3070.linearCheck = true ∨ cell3070.check = true :=
  Or.inl (by decide +kernel)

def cell3071 : QuadraticCell :=
  ⟨96, ![2, 35, 35, 46, 46], ![15, 213, 213, 279, 279], 3272493/10^8, 227747948/10^8⟩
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
end Profiles96_2688_3072
end QatlibOpenQuestions.MUB6.TaoPhaseGrid

#print axioms QatlibOpenQuestions.MUB6.TaoPhaseGrid.Profiles96_2688_3072.all_physical
