import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row123

private def oHint (j : Nat) : Nat := (if j < 440 then (if j < 409 then (if j < 406 then (if j < 404 then (if j = 403 then 0x4feb57ede1d96a558cc443d90903ff4fdd5 else 0) else (if j < 405 then (if j = 404 then 0x506ca7e9f4df6a9544aa3e9a78bbff4f5e5 else 0) else (if j = 405 then 0x4b6b6829d8dd6845dcbe4018d92fff4b5eb else 0))) else (if j < 407 then (if j = 406 then 0x4b6c6859dfe329e544a1381a691fff4b9f4 else 0) else (if j < 408 then (if j = 407 then 0x4c2b3865ccdc6ae564b33d99696bff4cdd8 else 0) else (if j = 408 then 0x4a2a188db7da68f5b0d14117e9a7ff4c5d5 else 0)))) else (if j < 412 then (if j < 410 then (if j = 409 then 0x4eab57f5d4e327e58cd3405b18ebff499df else 0) else (if j < 411 then (if j = 410 then 0x4f2cf7edece9684544b1391cf89fff485f4 else 0) else (if j = 411 then 0x496ac871b9e726c5a0cf3b5aa94fff469e9 else 0))) else (if j < 414 then (if j < 413 then (if j = 412 then 0x4929b851b6e2654620e34299095fff471e1 else 0) else (if j = 413 then 0x442948f595e425e60cd23c17e9f3ff471e5 else 0)) else (if j < 415 then (if j = 414 then 0x4a6a1831b8e027b60cd04159c963ff471da else 0) else (if j = 415 then 0x4c6bd81dd7e3ea8574a0395c991bff45de5 else 0))))) else (if j < 665 then (if j < 661 then (if j < 659 then (if j = 440 then 0x30a459a893387584b3a2958cd2a7ff1cfb5 else 0) else (if j < 660 then (if j = 659 then 0x4f90671b8b730ce552b930a886ae1338fff else 0) else (if j = 660 then 0x560f97c38b63ce855eb02f2ba6760334fff else 0))) else (if j < 663 then (if j < 662 then (if j = 661 then 0x5a0f87835f724d44d2e93329d611fc40bff else 0) else (if j = 662 then 0x48509737aa77cb8476cd26e69732253d3ff else 0)) else (if j < 664 then (if j = 663 then 0x4e90770f8a7a0b04aeea2fa706be0a417ff else 0) else (if j = 664 then 0x4f105787966e8d44b2c82a6926e611397ff else 0)))) else (if j < 668 then (if j < 666 then (if j = 665 then 0x4bced773b3708bd516a423a8c6ea3836bff else 0) else (if j < 667 then (if j = 666 then 0x4a4f0777b2708a34e2cc236937222636bff else 0) else (if j = 667 then 0x4e0ea7d7b6660cc4a6c0212b37161f32fff else 0))) else (if j < 670 then (if j < 669 then (if j = 668 then 0x554e1773916bcd0576af2aeb46661b357ff else 0) else (if j = 669 then 0x56cf17536b7a8b942b0e2ea816460446fff else 0)) else (if j < 671 then (if j = 670 then 0x488e9703738ccd11df4c18a8f7862e3a7ff else 0) else (if j = 671 then 0x5dcdc6b346721203bb322aedb5a2143afff else 0))))))

private def uHint (j : Nat) : Nat := (if j < 276 then (if j < 154 then (if j < 140 then (if j < 135 then (if j < 133 then (if j < 129 then (if j = 128 then 0x8000185a88791ada892f892066862e7a223 else 0) else (if j = 129 then 0x8000180a7b8d1c69b91c89a036a2287da12 else 0)) else (if j < 134 then (if j = 133 then 0x800017c6228a57e7b657942179b9436e234 else 0) else (if j = 134 then 0x800018ce4c9717667e0c95a189556270224 else 0))) else (if j < 137 then (if j < 136 then (if j = 135 then 0x80001782739011f84e3892221a113a6ca2d else 0) else (if j = 136 then 0x8000163e477fd5b9ce5e91a22a551a6da35 else 0)) else (if j < 138 then (if j = 137 then 0x800016f612999908462792a0da25337222c else 0) else (if j < 139 then (if j = 138 then 0x8000177e70a215b741f8916149ed4673e23 else 0) else (if j = 139 then 0x8000142a7a4de57a26665924545e62a7e3e else 0))))) else (if j < 146 then (if j < 144 then (if j < 141 then (if j = 140 then 0x800014fea05aa4b98a085ae444d64ea2645 else 0) else (if j = 141 then 0x8000138e8563a7698e305be4147656a3a4f else 0)) else (if j < 145 then (if j = 144 then 0x800015ce6151a1493e865ce384e24ba7234 else 0) else (if j = 145 then 0x800016663c4ae3083ec75de364e64ba862c else 0))) else (if j < 148 then (if j < 147 then (if j = 146 then 0x800015526e6522f8be4f5fa364f241a2e43 else 0) else (if j = 147 then 0x8000153e2b5ba54922805f2324c252a5639 else 0)) else (if j < 152 then (if j = 148 then 0x800014ae7158e7b886675be3f48e56a4e45 else 0) else (if j < 153 then (if j = 152 then 0x800018a66486db9925578da106de1f75e0e else 0) else (if j = 153 then 0x8000186a79959897ed948d22e745ff6e218 else 0)))))) else (if j < 192 then (if j < 161 then (if j < 156 then (if j < 155 then (if j = 154 then 0x80001946738b16b755d190e3f76df06621d else 0) else (if j = 155 then 0x800018ce43961ba769a090e2474e07709fd else 0)) else (if j < 160 then (if j = 156 then 0x800019e2308856458e7093e5b7e9dd5ce0e else 0) else (if j = 160 then 0x8000188e8584186869a78be3770dff6d226 else 0))) else (if j < 189 then (if j < 162 then (if j = 161 then 0x8000190a4c875c87ada3912287160971a01 else 0) else (if j = 162 then 0x800018de508dd8d68a138f64c78ded65e11 else 0)) else (if j < 190 then (if j = 189 then 0x800017c65080d588f62694e219e53c6d226 else 0) else (if j < 191 then (if j = 190 then 0x800017a683959258a9ea9321da253d6fa1c else 0) else (if j = 191 then 0x8000162e1a9099999e1892214a691d72e27 else 0))))) else (if j < 232 then (if j < 194 then (if j < 193 then (if j = 192 then 0x800017d2638e17d77e1393a239894871627 else 0) else (if j = 193 then 0x800015fa679855b90e198de35a512a70e1b else 0)) else (if j < 231 then (if j = 194 then 0x80001752758a96c901de92a2e9e93b71217 else 0) else (if j = 231 then 0x80001b66b93be149411f8497749a38c7df4 else 0))) else (if j < 273 then (if j < 272 then (if j = 232 then 0x80001c26725561c884f98b1744b24ec35d2 else 0) else (if j = 272 then 0x8000188152a1002d62b4a8950a9cb67e6be else 0)) else (if j < 274 then (if j = 273 then 0x800787a1b098001e2e819c9789e5107c6a2 else 0) else (if j < 275 then (if j = 274 then 0x800019d162958e29aa8ca8d4da24d987a94 else 0) else (if j = 275 then 0x800018ad7e9488dbe283a4154a18e083eab else 0))))))) else (if j < 608 then (if j < 285 then (if j < 280 then (if j < 278 then (if j < 277 then (if j = 276 then 0x8001d8316a9f001de698a515ca5ccd7f2b5 else 0) else (if j = 277 then 0x800019a97593081b6a7da9947a08d4866a7 else 0)) else (if j < 279 then (if j = 278 then 0x80001961638ed2a9b277a495a9d8e889e92 else 0) else (if j = 279 then 0x800019c16e9756d88e3aa515e9f0f28ca74 else 0))) else (if j < 282 then (if j < 281 then (if j = 280 then 0x800019457997ce6ac644a5557a18e487e8f else 0) else (if j = 281 then 0x8000193d2a9d892bbe92a6584a24cd8128d else 0)) else (if j < 283 then (if j = 282 then 0x80001a395c93d8278e65a755a9d8f18e270 else 0) else (if j < 284 then (if j = 283 then 0x80001a018f8c15e8aa3da65539a5038d677 else 0) else (if j = 284 then 0x800019e97b985dd791efa316a9a90992256 else 0))))) else (if j < 310 then (if j < 308 then (if j < 291 then (if j = 285 then 0x80001a71809be1062de2a496e9791b95a3a else 0) else (if j = 291 then 0x80001a79589297e86a2ca91519acea91676 else 0)) else (if j < 309 then (if j = 308 then 0x800237399a99401ec2859ed61a08ec7f2c0 else 0) else (if j = 309 then 0x800018d1a18b4edb4643a15589b8fd87e9c else 0))) else (if j < 397 then (if j < 312 then (if j = 310 then 0x80001965b28c583969eca1961989178da6e else 0) else (if j = 312 then 0x80001999849697b961efa31689c8fd8d66e else 0)) else (if j < 510 then (if j = 397 then 0x803ff5794d9969ea29c84b802ca641a72bb else 0) else (if j < 588 then (if j = 510 then 0x803ffbd4e8a5500acddfb35be54aaa5b20a else 0) else (if j = 588 then 0x800067ba6d641a5ffc71a4e306f65782d22 else 0)))))) else (if j < 617 then (if j < 612 then (if j < 610 then (if j < 609 then (if j = 608 then 0x8000170e1398a4080581961b8a99dd6b1c5 else 0) else (if j = 609 then 0x80001891db8e6507cd8099daba6ddf671dc else 0)) else (if j < 611 then (if j = 610 then 0x8000177e5ba05ec685af9559fa91d66e5e0 else 0) else (if j = 611 then 0x800017fe3493e0075d9f981aca71d56b1dd else 0))) else (if j < 614 then (if j < 613 then (if j = 612 then 0x800016ae22a4df690562961c7ac5c96b1be else 0) else (if j = 613 then 0x800017666bb89a373d5e941a7addc66c1e3 else 0)) else (if j < 615 then (if j = 614 then 0x8000189665aa1966d17b979a0a99c669df7 else 0) else (if j < 616 then (if j = 615 then 0x800019466fa19da519929758da6ddb69207 else 0) else (if j = 616 then 0x800018621da0e3276d34971b2a9dde64ddf else 0))))) else (if j < 705 then (if j < 674 then (if j < 618 then (if j = 617 then 0x8000190207906595f19e961b5a39fb645df else 0) else (if j = 618 then 0x800018a9e0b060674956929e5aa9e95e5ca else 0)) else (if j < 676 then (if j = 674 then 0x800018ad4da923c6b20771cb09a224a9250 else 0) else (if j < 703 then (if j = 676 then 0x800018513599e2a7fe336ecb695218ae262 else 0) else (if j = 703 then 0x803684c67e6698cd91c5890e55e9c5ffdbe else 0)))) else (if j < 745 then (if j < 706 then (if j = 705 then 0x803767da374599bce5e68e4e0615abffdbd else 0) else (if j = 706 then 0x80378c55573d1dfb65e5930ea60d89ffdc3 else 0)) else (if j < 747 then (if j = 745 then 0x80366805ae6759bcc9e68b0eb5e5b3ffdc0 else 0) else (if j < 748 then (if j = 747 then 0x8037be286d4b9c6b5a3a910f360590ffdbb else 0) else (if j = 748 then 0x8036ec9cc45a1c6b96008bcf75c99dffdcf else 0))))))))

private theorem pass000 :
    segment (fun k => checkPair 123 oHint uHint (123+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 123 oHint uHint (123+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 123 oHint uHint (123+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 123 oHint uHint (123+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 123 oHint uHint (123+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 123 oHint uHint (123+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 123 oHint uHint (123+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 123 oHint uHint (123+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 123 oHint uHint (123+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 123 oHint uHint (123+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 123 oHint uHint (123+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 123 oHint uHint (123+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 123 oHint uHint (123+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 123 oHint uHint (123+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 123 oHint uHint (123+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 123 oHint uHint (123+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 123 oHint uHint (123+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 123 oHint uHint (123+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 123 oHint uHint (123+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 123 oHint uHint (123+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 123 oHint uHint (123+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 123 oHint uHint (123+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 123 oHint uHint (123+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 123 oHint uHint (123+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 123 oHint uHint (123+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 123 oHint uHint (123+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 123 oHint uHint (123+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 123 oHint uHint (123+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 123 oHint uHint (123+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 123 oHint uHint (123+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 123 oHint uHint (123+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 123 oHint uHint (123+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 123 oHint uHint (123+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 123 oHint uHint (123+k)) 528 16 := by
  decide +kernel


private theorem pass544 :
    segment (fun k => checkPair 123 oHint uHint (123+k)) 544 16 := by
  decide +kernel


private theorem pass560 :
    segment (fun k => checkPair 123 oHint uHint (123+k)) 560 16 := by
  decide +kernel


private theorem pass576 :
    segment (fun k => checkPair 123 oHint uHint (123+k)) 576 16 := by
  decide +kernel


private theorem pass592 :
    segment (fun k => checkPair 123 oHint uHint (123+k)) 592 16 := by
  decide +kernel


private theorem pass608 :
    segment (fun k => checkPair 123 oHint uHint (123+k)) 608 16 := by
  decide +kernel


private theorem pass624 :
    segment (fun k => checkPair 123 oHint uHint (123+k)) 624 16 := by
  decide +kernel


private theorem pass640 :
    segment (fun k => checkPair 123 oHint uHint (123+k)) 640 16 := by
  decide +kernel


private theorem pass656 :
    segment (fun k => checkPair 123 oHint uHint (123+k)) 656 4 := by
  decide +kernel


theorem checked : Rows 123 124 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 (append_segment pass048 pass064))) (append_segment (append_segment pass080 pass096) (append_segment pass112 (append_segment pass128 pass144)))) (append_segment (append_segment (append_segment pass160 pass176) (append_segment pass192 (append_segment pass208 pass224))) (append_segment (append_segment pass240 (append_segment pass256 pass272)) (append_segment pass288 (append_segment pass304 pass320))))) (append_segment (append_segment (append_segment (append_segment pass336 pass352) (append_segment pass368 (append_segment pass384 pass400))) (append_segment (append_segment pass416 pass432) (append_segment pass448 (append_segment pass464 pass480)))) (append_segment (append_segment (append_segment pass496 pass512) (append_segment pass528 (append_segment pass544 pass560))) (append_segment (append_segment pass576 (append_segment pass592 pass608)) (append_segment pass624 (append_segment pass640 pass656))))))

end Row123

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
