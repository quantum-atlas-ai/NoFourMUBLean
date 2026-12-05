import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row406

private def oHint (j : Nat) : Nat := (if j < 664 then (if j < 660 then (if j < 607 then (if j < 454 then (if j = 442 then 0x36d34263c96b2267d5d91e6c03f7ff91579 else 0) else (if j = 454 then 0x37ce831bff57a2e721e70a6c343bee969b2 else 0)) else (if j < 659 then (if j = 607 then 0x331a4ffc9f4aad51d6f997bba5a77e2e421 else 0) else (if j = 659 then 0xf5257ffdcb1494ae8ceeed4d3770dbfe0e1 else 0))) else (if j < 662 then (if j < 661 then (if j = 660 then 0xf6661ff1fb00571ee4d8f04ac84caff3521 else 0) else (if j = 661 then 0xfb264ffdac12d41e8122f24b3824aefa4ff else 0)) else (if j < 663 then (if j = 662 then 0xf9a5bffdd316106ec117ff0d8708f1fa8a5 else 0) else (if j = 663 then 0xf0247ffda92591ed893be80e87992af54a7 else 0)))) else (if j < 668 then (if j < 666 then (if j < 665 then (if j = 664 then 0xfae60ffde207926ef917fe8c07a4baf80de else 0) else (if j = 665 then 0xf7682f7a0a1412ff60b9ffcc56f0d3f70e8 else 0)) else (if j < 667 then (if j = 666 then 0xf2a6fffdf71950fe60f5f4ccc77518f24ba else 0) else (if j = 667 then 0xf7a80fe61707520f0ce9ffcaa7d0d3ef0f0 else 0))) else (if j < 670 then (if j < 669 then (if j = 668 then 0xf9a8cffdfd11d59f308ff38997b4cbfc90a else 0) else (if j = 669 then 0xf826fffda223513dc947f28c97ccf9f70ba else 0)) else (if j < 671 then (if j = 670 then 0xf1a97ef1a0320dad41acffcd8718dff10d4 else 0) else (if j = 671 then 0xffe88ec5981f573de14afbc6d838a3fa126 else 0)))))

private def uHint (j : Nat) : Nat := (if j < 475 then (if j < 467 then (if j < 437 then (if j < 433 then (if j < 431 then (if j = 428 then 0x80001a3e8058e367f5589a65d51e5d95d3b else 0) else (if j = 431 then 0x80001a261c64a3a8856b9665153a7295d3a else 0)) else (if j < 436 then (if j = 433 then 0x80001a86454922694d7b9664f53a589d939 else 0) else (if j = 436 then 0x80001a6de67f9e87e1999765158a758d93a else 0))) else (if j < 439 then (if j < 438 then (if j = 437 then 0x80001a51f5775d29157d9464e56e7192d42 else 0) else (if j = 438 then 0x80001b1965911c9869a495a455a6928c12e else 0)) else (if j < 466 then (if j = 439 then 0x80001a69be775eb881ba94a445ae719253c else 0) else (if j = 466 then 0x80001706638e256785728bea9a0e444c529 else 0)))) else (if j < 471 then (if j < 469 then (if j < 468 then (if j = 467 then 0x800017022789a4b8b5818c2a79fa444d52b else 0) else (if j = 468 then 0x800017222a97a6089d2f8d6a7a563d4852b else 0)) else (if j < 470 then (if j = 469 then 0x8000177a5397a1e8294f8d6a2a2e2d4d536 else 0) else (if j = 470 then 0x8000164e7186e278b5948a2bc9da425011b else 0))) else (if j < 473 then (if j < 472 then (if j = 471 then 0x800016128d9622c8a54889ec8a1a374dd15 else 0) else (if j = 472 then 0x800016f229952319d5288d2b8a2a334a526 else 0)) else (if j < 474 then (if j = 473 then 0x8000157a478ba6e9ad5f8a2c5a06554a108 else 0) else (if j = 474 then 0x8000164a619fe3a990f88bec4a5a2f4a118 else 0))))) else (if j < 758 then (if j < 753 then (if j < 520 then (if j < 476 then (if j = 475 then 0x800014d27a90a4c9b56188ad3a0e474dcfd else 0) else (if j = 476 then 0x8000164a4b936308d97889aaaa1e3c51120 else 0)) else (if j < 524 then (if j = 520 then 0x800011b7f297164bc4f8745bb9e1638aa7b else 0) else (if j = 524 then 0x8000130b62a2dc89ed0f6fdc3a0d7289275 else 0))) else (if j < 756 then (if j < 754 then (if j = 753 then 0x800017fa868e985775e295aa1849c64820b else 0) else (if j = 754 then 0x80001702af8ed52821fe936b3891b043e1a else 0)) else (if j < 757 then (if j = 756 then 0x8000179ea47f9527d232942b2841bb43a20 else 0) else (if j = 757 then 0x8000184aa79353c6d20a94aad849ca42217 else 0)))) else (if j < 762 then (if j < 760 then (if j < 759 then (if j = 758 then 0x800018fe708a14b5f65f956987f5d345226 else 0) else (if j = 759 then 0x800018d69785d3b6664993ea17f1d444a28 else 0)) else (if j < 761 then (if j = 760 then 0x8000177e958057b871f5952a685dbe47211 else 0) else (if j = 761 then 0x800017eac08f1537bdc9952b8855c642e09 else 0))) else (if j < 767 then (if j < 766 then (if j = 762 then 0x80001746c48752889e0191aab899b942e22 else 0) else (if j = 766 then 0x800017365f7b9a5939f18fa877ce37561b3 else 0)) else (if j < 781 then (if j = 767 then 0x8000172e42879fc8d5a29167f7a63b5fd91 else 0) else (if j < 782 then (if j = 781 then 0x800017da3489dc5889c693a7a7f2315919e else 0) else (if j = 782 then 0x800017a610986078299394a727fe3260183 else 0)))))))

private theorem pass000 :
    segment (fun k => checkPair 406 oHint uHint (406+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 406 oHint uHint (406+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 406 oHint uHint (406+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 406 oHint uHint (406+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 406 oHint uHint (406+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 406 oHint uHint (406+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 406 oHint uHint (406+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 406 oHint uHint (406+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 406 oHint uHint (406+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 406 oHint uHint (406+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 406 oHint uHint (406+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 406 oHint uHint (406+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 406 oHint uHint (406+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 406 oHint uHint (406+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 406 oHint uHint (406+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 406 oHint uHint (406+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 406 oHint uHint (406+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 406 oHint uHint (406+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 406 oHint uHint (406+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 406 oHint uHint (406+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 406 oHint uHint (406+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 406 oHint uHint (406+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 406 oHint uHint (406+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 406 oHint uHint (406+k)) 368 9 := by
  decide +kernel


theorem checked : Rows 406 407 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment pass048 (append_segment pass064 pass080))) (append_segment (append_segment pass096 (append_segment pass112 pass128)) (append_segment pass144 (append_segment pass160 pass176)))) (append_segment (append_segment (append_segment pass192 (append_segment pass208 pass224)) (append_segment pass240 (append_segment pass256 pass272))) (append_segment (append_segment pass288 (append_segment pass304 pass320)) (append_segment pass336 (append_segment pass352 pass368)))))

end Row406

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
