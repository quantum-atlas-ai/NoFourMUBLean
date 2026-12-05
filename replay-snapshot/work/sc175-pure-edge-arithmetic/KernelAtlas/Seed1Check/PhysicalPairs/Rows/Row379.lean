import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row379

private def oHint (j : Nat) : Nat := (if j < 640 then (if j < 502 then (if j < 498 then (if j < 494 then (if j = 492 then 0x3d1dcd60f10077277a67e2928ba44667274 else 0) else (if j = 494 then 0x351c4dc492033a76e292ed118bec016aa7d else 0)) else (if j < 500 then (if j = 498 then 0x3d1e3cf90a007516d2afda558c28315fa75 else 0) else (if j = 500 then 0x391b4d84b4007866c6b1e5d22c14176727e else 0))) else (if j < 637 then (if j < 636 then (if j = 502 then 0x415aebfd090076a7ce99df12bb585c6d267 else 0) else (if j = 636 then 0xbf5b8c99bca064e9a4016d439b3f2d7de16 else 0)) else (if j < 638 then (if j = 637 then 0xbd985d81969f1f8ac8017c416afafd8e9f9 else 0) else (if j < 639 then (if j = 638 then 0xb69e2b3e009fe849080168c89a672f77a27 else 0) else (if j = 639 then 0xbaddeb59eca12908f40165475abf4375629 else 0))))) else (if j < 644 then (if j < 642 then (if j < 641 then (if j = 640 then 0xba1c0c5dc8a4e20a200171c5ba7b2181611 else 0) else (if j = 641 then 0xc2da0d417fa5a21a480170816b4b2486e0d else 0)) else (if j < 643 then (if j = 642 then 0xc819cdbd6ba99e6a143575001ba73683df1 else 0) else (if j = 643 then 0xc1d6ee314ca35b1b144381c01af6f198ddb else 0))) else (if j < 707 then (if j < 645 then (if j = 644 then 0xc456ee5545a5d77acc8887c01b3af7951ba else 0) else (if j = 645 then 0xc1dc8c79cea6243958016b83eb1b5477a12 else 0)) else (if j < 708 then (if j = 707 then 0xc2998dbd849d209a6c1177001b93058c9fe else 0) else (if j < 709 then (if j = 708 then 0xc1966e8d489d95ab4c908d001acecca55ab else 0) else (if j = 709 then 0xc518be193ba35c2a8c677b001b82f3945e4 else 0))))))

private def uHint (j : Nat) : Nat := (if j < 756 then (if j < 549 then (if j < 401 then (if j < 400 then (if j = 399 then 0x80001b3e7f4de258bd23959d054e34a95b0 else 0) else (if j = 400 then 0x80001af2894727186911951d252e42a95a9 else 0)) else (if j < 486 then (if j = 401 then 0x80001b9eb629e58990fc939cc4ee2bb31b5 else 0) else (if j < 547 then (if j = 486 then 0x80001b51d8745978e5b08fdb76163fa89a9 else 0) else (if j = 547 then 0x80001643029316f8c182711409dd62912e0 else 0)))) else (if j < 603 then (if j < 550 then (if j = 549 then 0x8000153aea9f19c8758f6e5499f564922d6 else 0) else (if j = 550 then 0x8000156b1c8fd2e9adb07312c9b558976e8 else 0)) else (if j < 752 then (if j = 603 then 0x8036fb0ce9551996b3b06555d7651f84fff else 0) else (if j < 754 then (if j = 752 then 0x800017f64f8f1c67c5c294e567cdf85b5fe else 0) else (if j = 754 then 0x800017628e91598849ac91e5c7d5e65921b else 0))))) else (if j < 767 then (if j < 759 then (if j < 757 then (if j = 756 then 0x800017da8a80d837f1ff92e717ddde53220 else 0) else (if j = 757 then 0x800018668a98574721c09666682dd153a15 else 0)) else (if j < 761 then (if j = 759 then 0x800018ca818ad5e6a61a94683809db4ee12 else 0) else (if j < 762 then (if j = 761 then 0x80001842ac911a88b52d94e447b5e05f21e else 0) else (if j = 762 then 0x800017d2ab85d77931898d256785fc5ba28 else 0)))) else (if j < 780 then (if j < 779 then (if j = 767 then 0x8000179a62855a37c60c996698e97457e21 else 0) else (if j = 779 then 0x800016e69889d5d901ea97e739796452e1c else 0)) else (if j < 781 then (if j = 780 then 0x80001806418e5b36623899a5d8b17f59a2b else 0) else (if j < 782 then (if j = 781 then 0x8000186e518757576a289b2608e98853224 else 0) else (if j = 782 then 0x8000185a3d949a56ca039b2588e18957a1d else 0))))))

private theorem pass000 :
    segment (fun k => checkPair 379 oHint uHint (379+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 379 oHint uHint (379+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 379 oHint uHint (379+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 379 oHint uHint (379+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 379 oHint uHint (379+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 379 oHint uHint (379+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 379 oHint uHint (379+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 379 oHint uHint (379+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 379 oHint uHint (379+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 379 oHint uHint (379+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 379 oHint uHint (379+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 379 oHint uHint (379+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 379 oHint uHint (379+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 379 oHint uHint (379+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 379 oHint uHint (379+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 379 oHint uHint (379+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 379 oHint uHint (379+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 379 oHint uHint (379+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 379 oHint uHint (379+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 379 oHint uHint (379+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 379 oHint uHint (379+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 379 oHint uHint (379+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 379 oHint uHint (379+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 379 oHint uHint (379+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 379 oHint uHint (379+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 379 oHint uHint (379+k)) 400 4 := by
  decide +kernel


theorem checked : Rows 379 380 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment pass048 (append_segment pass064 pass080))) (append_segment (append_segment pass096 (append_segment pass112 pass128)) (append_segment (append_segment pass144 pass160) (append_segment pass176 pass192)))) (append_segment (append_segment (append_segment pass208 (append_segment pass224 pass240)) (append_segment pass256 (append_segment pass272 pass288))) (append_segment (append_segment pass304 (append_segment pass320 pass336)) (append_segment (append_segment pass352 pass368) (append_segment pass384 pass400)))))

end Row379

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
