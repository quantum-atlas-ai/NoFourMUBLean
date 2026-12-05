import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row266

private def oHint (j : Nat) : Nat := (if j < 721 then (if j < 504 then (if j < 447 then (if j < 445 then (if j < 444 then (if j = 443 then 0x70542aea119bc9ba898fb8e0f0062c9f261 else 0) else (if j = 444 then 0x70d44b3e1e9f87da7580b6e130062aa0a62 else 0)) else (if j < 446 then (if j = 445 then 0x73541b5e189e06ba51a0b8e0900633a0e5b else 0) else (if j = 446 then 0x73d3abdde59a483acd8bb6a0800626a5e5e else 0))) else (if j < 456 then (if j < 448 then (if j = 447 then 0x7493cb5a0fa0488a717cb7e0900631a3258 else 0) else (if j = 448 then 0x75d3bbea019e078a757db4e0b0062aa665c else 0)) else (if j < 457 then (if j = 456 then 0x7793ac02079fc54a5994b620500634a5a55 else 0) else (if j < 503 then (if j = 457 then 0x77d3abb6179e872a0d91b7e0000635a5254 else 0) else (if j = 503 then 0x75133bb9c6954a7b1594b99fb00628a6659 else 0))))) else (if j < 662 then (if j < 506 then (if j < 505 then (if j = 504 then 0x78532c09d199c90add87b7dfb0062ca9252 else 0) else (if j = 505 then 0x78532be1df990a0aa183b7dfa0062ca8e54 else 0)) else (if j < 507 then (if j = 506 then 0x78935b86009b894a3995bb5f500639a524e else 0) else (if j < 618 then (if j = 507 then 0x8551aafa298c8b39b9c9bb1c500635b7a39 else 0) else (if j = 618 then 0xc35b653e8448b9db788f586c3007adbf92c else 0)))) else (if j < 666 then (if j < 663 then (if j = 662 then 0x564f38bd98f183f2db83ffd5f1facd22ed0 else 0) else (if j = 663 then 0x60cea80186e6843333d9ffd3d1d2ea2a6bf else 0)) else (if j < 669 then (if j = 666 then 0x660e895999e501e3b378ffd451a2f42fea4 else 0) else (if j < 720 then (if j = 669 then 0x5f0de7fd70ec87b23bddffd431e6db29ec6 else 0) else (if j = 720 then 0x85b7d7c1ee833a3684beffe7361ab53d864 else 0)))))) else (if j < 731 then (if j < 726 then (if j < 724 then (if j < 722 then (if j = 721 then 0x8576b865b18ff736b4c6ffe48592c44208f else 0) else (if j = 722 then 0x87b54835af87f7a6acedffe45592c845480 else 0)) else (if j < 725 then (if j = 724 then 0x7e7a573e4d727d76948affebb636a634c47 else 0) else (if j = 725 then 0x7d7a26c66d787b770077ffea85a2ce32861 else 0))) else (if j < 728 then (if j < 727 then (if j = 726 then 0x7a79c676946cbbc7307fffebb61ec22b059 else 0) else (if j = 727 then 0x7f78272a5575f8e7309dffe75552e73607f else 0)) else (if j < 729 then (if j = 728 then 0x7db637e6167f77874099ffe69572b43d899 else 0) else (if j < 730 then (if j = 729 then 0x7cf647324c73f84774a5ffe795a2c237488 else 0) else (if j = 730 then 0x8175a919ef7476f6d4c8ffe434cae2424a7 else 0))))) else (if j < 736 then (if j < 733 then (if j < 732 then (if j = 731 then 0x7d7548967055b6f790b2ffe4f4d2f0394af else 0) else (if j = 732 then 0x7f36f71e31747ae714afffe92582bd3c867 else 0)) else (if j < 734 then (if j = 733 then 0x8235374e1377b83748d3ffe6252ed440c83 else 0) else (if j < 735 then (if j = 734 then 0x79f7d65a9e697a67a884ffea452add32c73 else 0) else (if j = 735 then 0x7935075a5271f807c88dffe7f4debd3e09d else 0)))) else (if j < 738 then (if j < 737 then (if j = 736 then 0x7d34f7da5566b76790b0ffe5d492e43f4a5 else 0) else (if j = 737 then 0x7277770aa7667a37cc54ffebe55eaf2fc86 else 0)) else (if j < 739 then (if j = 738 then 0x75b6266ebe5f78d81c82ffea152ad42fc8b else 0) else (if j < 740 then (if j = 739 then 0x7337972ad164b867ec41ffe9c4fed42e4a0 else 0) else (if j = 740 then 0x7675b6a6d65a7888446fffe8e45aef358a0 else 0)))))))

private def uHint (j : Nat) : Nat := (if j < 350 then (if j < 320 then (if j < 304 then (if j < 296 then (if j < 285 then (if j = 281 then 0x803ff5ad34ad8f3ed607d0da86aa9d405cf else 0) else (if j = 285 then 0x803ff7354e991acb3a0aebdbb5da7c37dca else 0)) else (if j < 297 then (if j = 296 then 0x803cf73bf564aa647cdf5f7ff525e25e1e1 else 0) else (if j = 297 then 0x803cd717f96ea7e57ca262fff49ded5d9ea else 0))) else (if j < 311 then (if j < 307 then (if j = 304 then 0x803d8703ee5e2665f0f0667ff4bdee5a1e1 else 0) else (if j = 307 then 0x8034943baa7d968f8801a2f403521d585de else 0)) else (if j < 316 then (if j = 311 then 0x803786860591467ffdb3bb9b4696894d5fa else 0) else (if j = 316 then 0x800017628c805b9ca0be826837cda39059b else 0)))) else (if j < 327 then (if j < 323 then (if j < 322 then (if j = 320 then 0x80001676a47fd90c79177fa8b7ddb590987 else 0) else (if j = 322 then 0x8000167e5d911b3acd5c7b278859c48f185 else 0)) else (if j < 325 then (if j = 323 then 0x800017769188574ce8c77de857e9aa92d92 else 0) else (if j = 325 then 0x80001716a883d45bed477aa8d809b393d83 else 0))) else (if j < 348 then (if j < 331 then (if j = 327 then 0x8000163a4a9a988abd8977a73889d18fd7c else 0) else (if j = 331 then 0x800017c2628ed64a956d77a77861b69458c else 0)) else (if j < 349 then (if j = 348 then 0x80353417b777171fb4019eb4c36e1b579df else 0) else (if j = 349 then 0x8032c4b785739eee200198325402165d1ea else 0))))) else (if j < 418 then (if j < 354 then (if j < 352 then (if j < 351 then (if j = 350 then 0x803374e38d6f23cce4019d7253ee115c1e5 else 0) else (if j = 351 then 0x8035c5478769aa0b54019c73e39e0e5b9e9 else 0)) else (if j < 353 then (if j = 352 then 0x803264bb6973a50d04019831b3fa155f5ef else 0) else (if j = 353 then 0x803fc4bbed6432488c01a63c317a134f5f1 else 0))) else (if j < 416 then (if j < 356 then (if j = 354 then 0x803ae4f3cb612a5b14019e79524a1e509f9 else 0) else (if j = 356 then 0x803ff69f97616b9555269bfc815a1e4fa14 else 0)) else (if j < 417 then (if j = 416 then 0x8000168a698f97f9d5c678275881cd91579 else 0) else (if j = 417 then 0x800015f29f95116be98676a8c83dcf92970 else 0)))) else (if j < 713 then (if j < 429 then (if j < 419 then (if j = 418 then 0x800015f2be84d17dd92a78e807f5bc98980 else 0) else (if j = 419 then 0x800015c27098540cc15178e79825d293d79 else 0)) else (if j < 536 then (if j = 429 then 0x8000150dc47f6ab922108518181a7a71227 else 0) else (if j = 536 then 0x803ff46a1b9ff1e6fd6d6ea275bf72559e5 else 0))) else (if j < 718 then (if j < 715 then (if j = 713 then 0x80001ae4b3dd9873d2ae4c69bb5d556e64a else 0) else (if j = 715 then 0x80001a10d9df56149eab4ba93b89516ea4e else 0)) else (if j < 719 then (if j = 718 then 0x80001da009cf5a53e6c551e94b315b6d642 else 0) else (if j = 719 then 0x80001b40ace0d673beba4428ec7d316ea53 else 0))))))

private theorem pass000 :
    segment (fun k => checkPair 266 oHint uHint (266+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 266 oHint uHint (266+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 266 oHint uHint (266+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 266 oHint uHint (266+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 266 oHint uHint (266+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 266 oHint uHint (266+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 266 oHint uHint (266+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 266 oHint uHint (266+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 266 oHint uHint (266+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 266 oHint uHint (266+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 266 oHint uHint (266+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 266 oHint uHint (266+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 266 oHint uHint (266+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 266 oHint uHint (266+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 266 oHint uHint (266+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 266 oHint uHint (266+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 266 oHint uHint (266+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 266 oHint uHint (266+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 266 oHint uHint (266+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 266 oHint uHint (266+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 266 oHint uHint (266+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 266 oHint uHint (266+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 266 oHint uHint (266+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 266 oHint uHint (266+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 266 oHint uHint (266+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 266 oHint uHint (266+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 266 oHint uHint (266+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 266 oHint uHint (266+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 266 oHint uHint (266+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 266 oHint uHint (266+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 266 oHint uHint (266+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 266 oHint uHint (266+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 266 oHint uHint (266+k)) 512 5 := by
  decide +kernel


theorem checked : Rows 266 267 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 pass048)) (append_segment (append_segment pass064 pass080) (append_segment pass096 pass112))) (append_segment (append_segment (append_segment pass128 pass144) (append_segment pass160 pass176)) (append_segment (append_segment pass192 pass208) (append_segment pass224 pass240)))) (append_segment (append_segment (append_segment (append_segment pass256 pass272) (append_segment pass288 pass304)) (append_segment (append_segment pass320 pass336) (append_segment pass352 pass368))) (append_segment (append_segment (append_segment pass384 pass400) (append_segment pass416 pass432)) (append_segment (append_segment pass448 pass464) (append_segment pass480 (append_segment pass496 pass512))))))

end Row266

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
