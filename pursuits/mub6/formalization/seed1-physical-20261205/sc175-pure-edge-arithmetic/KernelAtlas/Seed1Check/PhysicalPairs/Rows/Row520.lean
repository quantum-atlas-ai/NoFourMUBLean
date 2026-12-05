import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row520

private def oHint (j : Nat) : Nat := (if j < 556 then (if j < 541 then (if j < 539 then (if j < 538 then (if j = 537 then 0xac1bd97ab1905812ee72006b097ac97c623 else 0) else (if j = 538 then 0xae5c590ecf885992d67c006a5936cd7c63b else 0)) else (if j < 540 then (if j = 539 then 0xae9db966d58d1902b65e006a9922ba7ea46 else 0) else (if j = 540 then 0xad5d498ecc8f19925a64006a4952c27ee37 else 0))) else (if j < 554 then (if j < 542 then (if j = 541 then 0xb0ddc90ed88398833680006a88fec27c252 else 0) else (if j = 542 then 0xaf1eb932e2865ab27e6d006a18fec17f24f else 0)) else (if j < 555 then (if j = 554 then 0xac9c6942a38c99b2fa7f006a998ad67be1b else 0) else (if j = 555 then 0xac5d7992a0905a22aa6e006a6996cd7de1c else 0)))) else (if j < 560 then (if j < 558 then (if j < 557 then (if j = 556 then 0xb01e88ead67fda430a88006a2906ce7be4a else 0) else (if j = 557 then 0xaedcd94eb8871932e28a006a096ad17c22f else 0)) else (if j < 559 then (if j = 558 then 0xae1ec97abe8a9ac2766e006a0946c67f238 else 0) else (if j = 559 then 0xb05ef912c3801a4302920069f922ce7ca44 else 0))) else (if j < 710 then (if j < 561 then (if j = 560 then 0xae1dd9169987db430e8a006a0986de7be1d else 0) else (if j = 561 then 0xaf1dd952a48918a34e84006aa95ece7b22f else 0)) else (if j < 738 then (if j = 710 then 0x8bab149a65936b54e230006a594b5195967 else 0) else (if j = 738 then 0x54e571ffbb52154c3e1b007d9675a5d8586 else 0)))))

private def uHint (j : Nat) : Nat := (if j < 741 then (if j < 629 then (if j < 624 then (if j < 575 then (if j = 544 then 0x80001645a668abb72aa04969d64e7d77a49 else 0) else (if j < 622 then (if j = 575 then 0x800017ee7c95df57a9563577c99d17bd548 else 0) else (if j = 622 then 0x803665cd5e73959ffe062b6e664da7f0571 else 0))) else (if j < 627 then (if j < 625 then (if j = 624 then 0x8036b6097a6c53cffe1630ed264daaf096d else 0) else (if j = 625 then 0x803695a54f6dd64ffe2a33ed2645aaed56e else 0)) else (if j < 628 then (if j = 627 then 0x803526754a7f940ffdd82eed963dbcea176 else 0) else (if j = 628 then 0x80375641396d151ffe3329ef96559bf1d68 else 0)))) else (if j < 711 then (if j < 670 then (if j < 658 then (if j = 629 then 0x8035c5f54779d56ffdfc312d5659bae8972 else 0) else (if j = 658 then 0x800017a1b5928f6ada6a5a6a9a093ead185 else 0)) else (if j < 671 then (if j = 670 then 0x803f797e2a7753447b490072879e6e8466d else 0) else (if j = 671 then 0x803ff87e4d5a5de5b6e00774681e4f80247 else 0))) else (if j < 721 then (if j < 712 then (if j = 711 then 0x800014c4dda5a719c2713d24e8c9afafe2b else 0) else (if j = 712 then 0x8000126c93cc696a526b3966d8c58fb6a29 else 0)) else (if j < 730 then (if j = 721 then 0x80032ffcd373e8d41dcfbe98b8c1fc5a5e4 else 0) else (if j = 730 then 0x8007effd365b6953d5d9b718c899fe5f5f8 else 0))))) else (if j < 768 then (if j < 744 then (if j < 742 then (if j = 741 then 0x800018bd0daaa984566c53633a1a716d9d7 else 0) else (if j < 743 then (if j = 742 then 0x80001908f49aa7b4eea754e3a9ca776cddd else 0) else (if j = 743 then 0x800019392fa6e865321358231a06666fdce else 0))) else (if j < 758 then (if j < 757 then (if j = 744 then 0x800019910a9e279332d353236a1e726c1de else 0) else (if j = 757 then 0x8000181d88a565d60dfb5124e9f658761c2 else 0)) else (if j < 763 then (if j = 758 then 0x800018f12da064646ab450a4fa1e616e9d4 else 0) else (if j = 763 then 0x800016dda767e6495e42406348e1d3aaa1b else 0)))) else (if j < 772 then (if j < 770 then (if j < 769 then (if j = 768 then 0x80001431599a65ca3a413da508c9b2b161d else 0) else (if j = 769 then 0x800016c5238124a96a7c3e6348d5c6abe31 else 0)) else (if j < 771 then (if j = 770 then 0x800014c114a0e3fa1a6c3c64a8c9aab1a2e else 0) else (if j = 771 then 0x800012b92dace6ea56673c6528bda5b222f else 0))) else (if j < 774 then (if j < 773 then (if j = 772 then 0x8000150db56f65ca22613da308c9ceade29 else 0) else (if j = 773 then 0x800013d19193a35a9e4b3ce478c1b1b2625 else 0)) else (if j < 775 then (if j = 774 then 0x8000120951b325aaee463fa4b8c197b3e2f else 0) else (if j = 775 then 0x800015116b8ca6496a5941e3e8d1bcaaa2a else 0))))))

private theorem pass000 :
    segment (fun k => checkPair 520 oHint uHint (520+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 520 oHint uHint (520+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 520 oHint uHint (520+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 520 oHint uHint (520+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 520 oHint uHint (520+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 520 oHint uHint (520+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 520 oHint uHint (520+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 520 oHint uHint (520+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 520 oHint uHint (520+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 520 oHint uHint (520+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 520 oHint uHint (520+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 520 oHint uHint (520+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 520 oHint uHint (520+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 520 oHint uHint (520+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 520 oHint uHint (520+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 520 oHint uHint (520+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 520 oHint uHint (520+k)) 256 7 := by
  decide +kernel


theorem checked : Rows 520 521 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 pass048)) (append_segment (append_segment pass064 pass080) (append_segment pass096 pass112))) (append_segment (append_segment (append_segment pass128 pass144) (append_segment pass160 pass176)) (append_segment (append_segment pass192 pass208) (append_segment pass224 (append_segment pass240 pass256)))))

end Row520

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
