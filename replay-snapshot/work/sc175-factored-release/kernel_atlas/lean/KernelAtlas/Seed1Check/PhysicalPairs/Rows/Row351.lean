import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row351

private def oHint (j : Nat) : Nat := (if j < 588 then (if j < 419 then (if j < 416 then (if j < 404 then (if j = 403 then 0xc1de538b0a543ff6891955f2170b9d3d936 else 0) else (if j = 404 then 0xc55de386f458fff66528513326e78136d77 else 0)) else (if j < 417 then (if j = 416 then 0x33e45ab13e758f6ffd52c3d54860bdf090b else 0) else (if j < 418 then (if j = 417 then 0x3ae3aa9567798e9ffd2bb994e858daeb134 else 0) else (if j = 418 then 0x38631ae96b77ccfffd36b9d458649cf6d48 else 0)))) else (if j < 421 then (if j < 420 then (if j = 419 then 0x38a33ab9487c505ffd1cbb16381cacf3535 else 0) else (if j = 420 then 0x2325ad00d675917ed54edad3480083ffce2 else 0)) else (if j < 512 then (if j = 421 then 0x2d231cb509780fbdf578c6940838b1ffceb else 0) else (if j < 518 then (if j = 512 then 0xa2b4817348a200aa8b1f20768a0c0190b59 else 0) else (if j = 518 then 0x97b4216744a6c92ace7b23f3da88018f75a else 0))))) else (if j < 684 then (if j < 593 then (if j < 591 then (if j = 588 then 0xa232124b1fa0c01a77252b3369ac438eb3f else 0) else (if j = 591 then 0x9db4315b55a8c53b568225b32a400185f97 else 0)) else (if j < 596 then (if j = 593 then 0xaaf3922b449ec019df3629b4a940298179c else 0) else (if j < 597 then (if j = 596 then 0x8cb3c0ab3fb60edc8da5286f2b40018139e else 0) else (if j = 597 then 0x8b7240ab29a951fad62c306faac8018eb5e else 0)))) else (if j < 716 then (if j < 714 then (if j = 684 then 0x78966ffd482823c829dd74a4e838ab926e4 else 0) else (if j = 714 then 0x7d184ffd7a1ca6577dda77a4381506862c2 else 0)) else (if j < 718 then (if j = 716 then 0x78113e220b07a0ea5db65a6b784801dbe68 else 0) else (if j < 724 then (if j = 718 then 0x7cd37bc6ca00606aa1a155ad484c5eeb9c1 else 0) else (if j = 724 then 0x8d2b3aba2f282387029c8cdca5dbff8606e else 0))))))

private def uHint (j : Nat) : Nat := (if j < 492 then (if j < 435 then (if j < 389 then (if j < 386 then (if j < 385 then (if j = 384 then 0x8009384a1f4df0b48e554eeb164b25d6001 else 0) else (if j = 385 then 0x8006188635522f444e454f6bd61f17d8001 else 0)) else (if j < 387 then (if j = 386 then 0x800807ca3b51ed852a564e6b965f11d7c01 else 0) else (if j < 388 then (if j = 387 then 0x8004a83a4b5bec04be33512c561b0ad7c01 else 0) else (if j = 388 then 0x800867ea1955ecc5ba4b502b067b0ed7401 else 0)))) else (if j < 425 then (if j < 395 then (if j = 389 then 0x800b09023869e7879d89742846b5e8ffc16 else 0) else (if j < 397 then (if j = 395 then 0x800a593a427127e73d6674e89685e9ffc19 else 0) else (if j = 397 then 0x800a094a775dae76c52f79e80639e7ffc26 else 0))) else (if j < 430 then (if j = 425 then 0x802fcbe9f955e048899c9da3270268c9401 else 0) else (if j < 434 then (if j = 430 then 0x802e9bd5a764df2891c49b23d7065bcc801 else 0) else (if j = 434 then 0x802e6bd57d6c5ce899f09b23e71255cd801 else 0))))) else (if j < 473 then (if j < 468 then (if j < 466 then (if j = 435 then 0x802d5bad666edd58cdf295e4872e54cec01 else 0) else (if j < 467 then (if j = 466 then 0x800717de3e58eec402684d2ba62f16da801 else 0) else (if j = 467 then 0x8007c7ca1b596d251e644deb066b0ddac01 else 0))) else (if j < 470 then (if j = 468 then 0x800697e62160eca4ce53502b364710d9001 else 0) else (if j < 471 then (if j = 470 then 0x8006a76a45592b551a6e4cabc66700dc801 else 0) else (if j = 471 then 0x8004e75e5b626a24c65e4eac7636fcdb801 else 0)))) else (if j < 488 then (if j < 475 then (if j = 473 then 0x8008e72a275b6c956e6d4deae67f12d8801 else 0) else (if j < 487 then (if j = 475 then 0x800726aa4263e9e592724e2b6682fddb401 else 0) else (if j = 487 then 0x8032568b8478d8455a1e57f8a6d9e8dd401 else 0))) else (if j < 490 then (if j = 488 then 0x803306db996bd92536245778a6f5dcdec01 else 0) else (if j < 491 then (if j = 490 then 0x8032b66391735805fa0e57f8f6f5dedcc01 else 0) else (if j = 491 then 0x803287438a685bf5060757b8e6f9cae1c01 else 0)))))) else (if j < 660 then (if j < 500 then (if j < 495 then (if j < 493 then (if j = 492 then 0x8032a7cb9c5f9964da2855b89729bbe6001 else 0) else (if j = 493 then 0x8032b72ba0645725ca235638972dc6e2401 else 0)) else (if j < 496 then (if j = 495 then 0x8031a63f8a769a750e245ab776f9e2dec01 else 0) else (if j < 497 then (if j = 496 then 0x8031964f9078d6b5623859774709e5df001 else 0) else (if j = 497 then 0x803236eb9d679a34fe2958f78721d1e2001 else 0)))) else (if j < 619 then (if j < 501 then (if j = 500 then 0x8030e6e37d6e5c34ea175a77271dcbe3801 else 0) else (if j < 502 then (if j = 501 then 0x803196878c6e1965c61559b79729d1e0801 else 0) else (if j = 502 then 0x8030d737886b1805462f58b6a74dc5e6401 else 0))) else (if j < 623 then (if j = 619 then 0x8000191e7a57adf435fe6e6d5591edb953a else 0) else (if j < 659 then (if j = 623 then 0x800018463b50b264c623672d05c5cec8533 else 0) else (if j = 659 then 0x8007c8de015c2c5965387422e62f08da001 else 0))))) else (if j < 667 then (if j < 664 then (if j < 661 then (if j = 660 then 0x800b88c2434b3058c9287363564b04d9401 else 0) else (if j < 662 then (if j = 661 then 0x8009d8ae1b55edf8e9497423163f12d6401 else 0) else (if j = 662 then 0x8006f975fa68a848f9417623b636e0de401 else 0))) else (if j < 665 then (if j = 664 then 0x8009b93a1e59ec18c93875238642f1db801 else 0) else (if j < 666 then (if j = 665 then 0x8009796a2267eb18d0fd7424162adde0801 else 0) else (if j = 666 then 0x8008194e2b65a848a53c74646646cfe0c01 else 0)))) else (if j < 762 then (if j < 668 then (if j = 667 then 0x800979725259acf8310f75a42626e1de001 else 0) else (if j < 757 then (if j = 668 then 0x800848c2415a2f88e4f4742366070ada801 else 0) else (if j = 757 then 0x800db5fe608d9eeb851e49a679221effc0a else 0))) else (if j < 778 then (if j = 762 then 0x8014c56a9e7a5d2d40fe4e66a8e603ffc1e else 0) else (if j < 780 then (if j = 778 then 0x800016e5486a22568f924c61297242f1053 else 0) else (if j = 780 then 0x800016c94f8364a5a3445060698648e5873 else 0)))))))

private theorem pass000 :
    segment (fun k => checkPair 351 oHint uHint (351+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 351 oHint uHint (351+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 351 oHint uHint (351+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 351 oHint uHint (351+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 351 oHint uHint (351+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 351 oHint uHint (351+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 351 oHint uHint (351+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 351 oHint uHint (351+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 351 oHint uHint (351+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 351 oHint uHint (351+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 351 oHint uHint (351+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 351 oHint uHint (351+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 351 oHint uHint (351+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 351 oHint uHint (351+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 351 oHint uHint (351+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 351 oHint uHint (351+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 351 oHint uHint (351+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 351 oHint uHint (351+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 351 oHint uHint (351+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 351 oHint uHint (351+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 351 oHint uHint (351+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 351 oHint uHint (351+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 351 oHint uHint (351+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 351 oHint uHint (351+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 351 oHint uHint (351+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 351 oHint uHint (351+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 351 oHint uHint (351+k)) 416 16 := by
  decide +kernel


theorem checked : Rows 351 352 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment pass048 (append_segment pass064 pass080))) (append_segment (append_segment pass096 (append_segment pass112 pass128)) (append_segment (append_segment pass144 pass160) (append_segment pass176 pass192)))) (append_segment (append_segment (append_segment pass208 (append_segment pass224 pass240)) (append_segment (append_segment pass256 pass272) (append_segment pass288 pass304))) (append_segment (append_segment pass320 (append_segment pass336 pass352)) (append_segment (append_segment pass368 pass384) (append_segment pass400 pass416)))))

end Row351

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
