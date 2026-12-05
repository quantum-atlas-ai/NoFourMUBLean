import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row547

private def oHint (j : Nat) : Nat := (if j < 568 then (if j < 565 then (if j < 563 then (if j = 562 then 0x4d2707ebff548e25ee513364e66e486af4f else 0) else (if j < 564 then (if j = 563 then 0x49e7b7e7ff470e1612822da67636416bb5d else 0) else (if j = 564 then 0x49a837dbff400f3622892fa636524167764 else 0))) else (if j < 566 then (if j = 565 then 0x4aa8386fff4a8e35ae672c66f652426cf4f else 0) else (if j < 567 then (if j = 566 then 0x4527b833ff3e4be612b229686626496735d else 0) else (if j = 567 then 0x4de6789bff5c8b75a64032a54692566bb30 else 0)))) else (if j < 571 then (if j < 569 then (if j = 568 then 0x48e7a8dfff4f0af596712c284636446c741 else 0) else (if j < 570 then (if j = 569 then 0x4ae6886fff528a65f6703066a64e4a6b742 else 0) else (if j = 570 then 0x4ba8c7c3ff459065fe7030e7160e206f366 else 0))) else (if j < 573 then (if j < 572 then (if j = 571 then 0x49e79847ff4f4c65de702da7f6023270350 else 0) else (if j = 572 then 0x4c272793ff504dd6366c35e5f6122d6cb5e else 0)) else (if j < 574 then (if j = 573 then 0x4e674857ff5b8e357e3632a626463771b3e else 0) else (if j = 574 then 0x4b278823ff528e25a25d31a6764a3b6bb4f else 0)))))

private def uHint (j : Nat) : Nat := (if j < 710 then (if j < 646 then (if j < 581 then (if j < 579 then (if j < 577 then (if j = 576 then 0x803ff41ab67d5e0ce536c1e115619c43ae5 else 0) else (if j = 577 then 0x803ff4b2966fd87d11b3bca285e1ad3b2d3 else 0)) else (if j < 580 then (if j = 579 then 0x803ff3f6a372d93dd58cc81f8571be3facc else 0) else (if j = 580 then 0x803ff4928a67d34e11f9c360c5f5cf372bb else 0))) else (if j < 583 then (if j < 582 then (if j = 581 then 0x803ff4b29a84d45eb932bfa04571b93eeec else 0) else (if j = 582 then 0x803ff57e667f0fae71a5bf6075cdd7372d3 else 0)) else (if j < 631 then (if j = 583 then 0x803f448a857e0d5ffd8ac59e8595da3bed1 else 0) else (if j < 632 then (if j = 631 then 0x803ff918807835b929b664f93920ae99d7f else 0) else (if j = 632 then 0x803ff57ca9a12a29128c683ad8fcc78b980 else 0))))) else (if j < 650 then (if j < 648 then (if j < 647 then (if j = 646 then 0x803ff452508c1b2d0977b9e3d579ab3f2d6 else 0) else (if j = 647 then 0x803ff362a57c587e4d77bbe2c59da03eee1 else 0)) else (if j < 649 then (if j = 648 then 0x803ff32e947512ff5dc3c22105b1c13b6c9 else 0) else (if j = 649 then 0x803bd3da83878efffd77b7a015c5cb472c7 else 0))) else (if j < 652 then (if j < 651 then (if j = 650 then 0x803ff3f64c8bd0ff35a8bb62b5a1c3396d5 else 0) else (if j = 651 then 0x803ff462348c136ed595c4209555dd3bac6 else 0)) else (if j < 654 then (if j = 652 then 0x803ff3e2437815fdfe05c6a175a5db386a7 else 0) else (if j < 658 then (if j = 654 then 0x803c641249914f9ffd72bcdf9579dc45ac1 else 0) else (if j = 658 then 0x803ff2d62d8656cfc9a4b760e5a5e440ec3 else 0)))))) else (if j < 731 then (if j < 722 then (if j < 712 then (if j < 711 then (if j = 710 then 0x803ff762057b49a6c7eb3a6ce842655da5e else 0) else (if j = 711 then 0x80001cb92789a5f57dced3d198e21f47a21 else 0)) else (if j < 720 then (if j = 712 then 0x80001ae5239a65c651d1c71328f2244ce1d else 0) else (if j = 720 then 0x800016910a8a25994a7f6318c8e6078f66b else 0))) else (if j < 726 then (if j < 724 then (if j = 722 then 0x8000182d675e26490a7362d7c906278ae66 else 0) else (if j = 724 then 0x8000150110a165197e7965d978d5ea90e70 else 0)) else (if j < 727 then (if j = 726 then 0x8000144d3394e5fa3e78625858d5fe93e6f else 0) else (if j < 729 then (if j = 727 then 0x80001879ad4ba8d8ea4465d7191e358865a else 0) else (if j = 729 then 0x8000163173716549f26e629798f21890667 else 0))))) else (if j < 763 then (if j < 734 then (if j < 733 then (if j = 731 then 0x80030bbe05006b6896366c55e92a4483255 else 0) else (if j = 733 then 0x80001731b55a25f95a6664975906278ae65 else 0)) else (if j < 738 then (if j = 734 then 0x80001561b673a629be546697b8f6178d262 else 0) else (if j < 751 then (if j = 738 then 0x80001499cd70650a7a5f655738e61191a67 else 0) else (if j = 751 then 0x8012fffc9762e5c5123db415781a0d5f249 else 0)))) else (if j < 765 then (if j < 764 then (if j = 763 then 0x80001e714270273501b5dc9038de194362a else 0) else (if j = 764 then 0x8001effd4454669489e4df4ff8c20b43a37 else 0)) else (if j < 769 then (if j = 765 then 0x8001affd6a48a8946dd3dbd008c61244a3a else 0) else (if j < 775 then (if j = 769 then 0x80001e5d2a74a46509ecdb90a8ca1144e2e else 0) else (if j = 775 then 0x80001cb95c832634e5d3d11118de224a227 else 0)))))))

private theorem pass000 :
    segment (fun k => checkPair 547 oHint uHint (547+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 547 oHint uHint (547+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 547 oHint uHint (547+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 547 oHint uHint (547+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 547 oHint uHint (547+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 547 oHint uHint (547+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 547 oHint uHint (547+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 547 oHint uHint (547+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 547 oHint uHint (547+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 547 oHint uHint (547+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 547 oHint uHint (547+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 547 oHint uHint (547+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 547 oHint uHint (547+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 547 oHint uHint (547+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 547 oHint uHint (547+k)) 224 12 := by
  decide +kernel


theorem checked : Rows 547 548 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment (append_segment pass048 pass064) (append_segment pass080 pass096))) (append_segment (append_segment (append_segment pass112 pass128) (append_segment pass144 pass160)) (append_segment (append_segment pass176 pass192) (append_segment pass208 pass224))))

end Row547

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
