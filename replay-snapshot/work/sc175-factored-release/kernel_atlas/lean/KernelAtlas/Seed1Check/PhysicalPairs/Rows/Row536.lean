import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row536

private def oHint (j : Nat) : Nat := (if j < 569 then (if j < 567 then (if j < 564 then (if j = 562 then 0x5329d7cbff4f4e96be33292a8689cf8472b else 0) else (if j = 564 then 0x4feae803ff3dced6d26225ad9675b281337 else 0)) else (if j < 568 then (if j = 567 then 0x52293873ff568c364e2e24ebe691de86b0d else 0) else (if j = 568 then 0x4eaab8f7ff478ad64a5e1e71763da889f0a else 0))) else (if j < 573 then (if j < 572 then (if j = 569 then 0x50e9485bff4d0b469a5525ee1655c086b12 else 0) else (if j = 572 then 0x5269f787ff4b4e1712492daba639b584f34 else 0)) else (if j < 574 then (if j = 573 then 0x54aa2827ff53ce86761e296c1659bd8b713 else 0) else (if j = 574 then 0x4eea583fff4d4da6524723adc655bc85f28 else 0))))

private def uHint (j : Nat) : Nat := (if j < 692 then (if j < 638 then (if j < 634 then (if j < 631 then (if j < 630 then (if j = 602 then 0x800019519060e6e4c6f3373168ba176aa1f else 0) else (if j = 630 then 0x803ff800a287f457ce0780b688609d809de else 0)) else (if j < 633 then (if j = 631 then 0x803ff8389d83b52851e17ef668308e861ed else 0) else (if j = 633 then 0x80001783a457e146c5538462ccbe1758d1d else 0))) else (if j < 636 then (if j < 635 then (if j = 634 then 0x8000188bc24922e635378aa31cfa0255512 else 0) else (if j = 635 then 0x8000181bb64824362d5289e2eca20756925 else 0)) else (if j < 637 then (if j = 636 then 0x803ff86a505593c8bad71e328aca195f216 else 0) else (if j = 637 then 0x803ff8222a5c11e8fb031970da9e315fe36 else 0)))) else (if j < 688 then (if j < 645 then (if j < 639 then (if j = 638 then 0x803ff8be7b3f1699aa8921b42ae60d5be03 else 0) else (if j = 639 then 0x803ff8fa7c4715b92e8626f4cae9ff5a9f5 else 0)) else (if j < 655 then (if j = 645 then 0x803ff8c6534853e942cf23315a7a1e5f226 else 0) else (if j = 655 then 0x8039f4b642850b9ffdc09f9d979e0259658 else 0))) else (if j < 690 then (if j < 689 then (if j = 688 then 0x800018efdd4525f5b9058f22bcf1f752520 else 0) else (if j = 689 then 0x8000182fcb4fe1e6b11c88225cf20f5611a else 0)) else (if j < 691 then (if j = 690 then 0x80001663b46161272d4e7d230ca6195e524 else 0) else (if j = 691 then 0x800016ebca522226dd557fe38cf60a5bd17 else 0))))) else (if j < 700 then (if j < 696 then (if j < 694 then (if j < 693 then (if j = 692 then 0x8000162fdb5b9f77d93b76639cee1c61914 else 0) else (if j = 693 then 0x800017dbdd47e336c92583630cfa0a5811d else 0)) else (if j < 695 then (if j = 694 then 0x800017fbd94c6655f91483e3cd09f756d24 else 0) else (if j = 695 then 0x80001657e460235725077464ed16075f11c else 0))) else (if j < 698 then (if j < 697 then (if j = 696 then 0x800016c3c454a436a54b7da3fcde035c921 else 0) else (if j = 697 then 0x800017dbaa48a197115c8f20ec12145bd30 else 0)) else (if j < 699 then (if j = 698 then 0x8000192fcd306566553a8d22acd9f655923 else 0) else (if j = 699 then 0x8000170ba04f6416dd677ba3dcaa055f12c else 0)))) else (if j < 706 then (if j < 702 then (if j < 701 then (if j = 700 then 0x8000185fd4432546a10d7c244d75f459119 else 0) else (if j = 701 then 0x8000197f584ba7c5614689225ccdeb5793d else 0)) else (if j < 704 then (if j = 702 then 0x8000166fa35da476e94a7364fd05fc62121 else 0) else (if j = 704 then 0x8000176f98616596890d72253d69f05f120 else 0))) else (if j < 731 then (if j < 707 then (if j = 706 then 0x80001cbe475a67d4a97b925dacf1df56967 else 0) else (if j = 707 then 0x803ff7a23c665158431e1d30ea922c60a2c else 0)) else (if j < 766 then (if j = 731 then 0x80001a59e01baa08f6455c9a5ab9f086631 else 0) else (if j < 778 then (if j = 766 then 0x800017e150a4697602116fda7b8e5c5460a else 0) else (if j = 778 then 0x8000180d33a7e9b4e25a70194bd2604e220 else 0)))))))

private theorem pass000 :
    segment (fun k => checkPair 536 oHint uHint (536+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 536 oHint uHint (536+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 536 oHint uHint (536+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 536 oHint uHint (536+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 536 oHint uHint (536+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 536 oHint uHint (536+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 536 oHint uHint (536+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 536 oHint uHint (536+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 536 oHint uHint (536+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 536 oHint uHint (536+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 536 oHint uHint (536+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 536 oHint uHint (536+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 536 oHint uHint (536+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 536 oHint uHint (536+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 536 oHint uHint (536+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 536 oHint uHint (536+k)) 240 7 := by
  decide +kernel


theorem checked : Rows 536 537 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 pass048)) (append_segment (append_segment pass064 pass080) (append_segment pass096 pass112))) (append_segment (append_segment (append_segment pass128 pass144) (append_segment pass160 pass176)) (append_segment (append_segment pass192 pass208) (append_segment pass224 pass240))))

end Row536

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
