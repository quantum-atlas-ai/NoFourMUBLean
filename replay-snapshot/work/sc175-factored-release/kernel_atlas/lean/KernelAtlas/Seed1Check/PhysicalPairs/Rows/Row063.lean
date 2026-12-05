import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row063

private def oHint (j : Nat) : Nat := (if j < 160 then (if j < 152 then (if j < 142 then (if j < 129 then (if j = 128 then 0x5e76233689f8ad635122006de8e6e970644 else 0) else (if j < 130 then (if j = 129 then 0x62f713926ffc3032bd0f006b29cf056a634 else 0) else (if j = 130 then 0x5434a33294f56d21d988006e17fac380264 else 0))) else (if j < 143 then (if j = 142 then 0x7147eeadf827c9d717847cfff2f4cca95e8 else 0) else (if j < 151 then (if j = 143 then 0x68868fb5da174947979280fff2a8aac25aa else 0) else (if j = 151 then 0x77479e9dc82787a7dfac837ff334c6ac5b9 else 0)))) else (if j < 155 then (if j < 153 then (if j = 152 then 0x5372b4ca8df26c40e583006dd7d29b8029a else 0) else (if j < 154 then (if j = 153 then 0x5b74949669f4af50e978006bc916c47b254 else 0) else (if j = 154 then 0x54ef75da5ce56b5005eb0bac97b67d88685 else 0))) else (if j < 157 then (if j < 156 then (if j = 155 then 0x53ade64a75dbaa3005ef13aae7565d896b5 else 0) else (if j = 156 then 0x5468078a40bfe56006902a2a36721e93eb2 else 0)) else (if j < 158 then (if j = 157 then 0x52aa969a4ecf67d006591feb76a64591e9b else 0) else (if j = 158 then 0x4def156e89e129e006010cecc6d6618d2be else 0))))) else (if j < 198 then (if j < 163 then (if j < 161 then (if j = 160 then 0x5a34b41a58f7efd12185006c28feea7c62a else 0) else (if j < 162 then (if j = 161 then 0x536bb67267d5a9c006101aea67125e8c2a2 else 0) else (if j = 162 then 0x54ace6225cd5aa90062319aaa75a658e283 else 0))) else (if j < 196 then (if j < 164 then (if j = 163 then 0x51a9470664c2a690066e25e9e65e2493ec6 else 0) else (if j = 164 then 0x5628d78253c2a6f0065a272926ce3090ab3 else 0)) else (if j < 197 then (if j = 196 then 0x7508fe36073486f7c761797ff341029fdd2 else 0) else (if j = 197 then 0x71877e51fa2c4ca6db697c7ff2fcd1a65ed else 0)))) else (if j < 201 then (if j < 199 then (if j = 198 then 0x7908add6282f4bb6e358787ff388f09e5db else 0) else (if j < 200 then (if j = 199 then 0x6f06cee1f7238aa78f617dbff318cdb859f else 0) else (if j = 200 then 0x73864eb9d21f4d07039e843ff31ca1b4dbd else 0))) else (if j < 205 then (if j < 204 then (if j = 201 then 0x70479f26151b48679f757cbff330ccb8d9c else 0) else (if j = 204 then 0x6c061fe1b8150688a79c85bff2e8aecbd5e else 0)) else (if j < 206 then (if j = 205 then 0x7948de52032bc677cb897d3ff380eba55b5 else 0) else (if j = 206 then 0x7f889d5dee390ac777717ffff3c4eb9edb2 else 0))))))

private def uHint (j : Nat) : Nat := (if j < 392 then (if j < 306 then (if j < 293 then (if j < 228 then (if j < 185 then (if j < 182 then (if j = 179 then 0x8038a776583e3a763d9a6196a8bbff4b1b7 else 0) else (if j = 182 then 0x80385679c36939d695b86457386fff509a0 else 0)) else (if j < 226 then (if j = 185 then 0x803895ea26623a06d1846256f86fff4c5bb else 0) else (if j = 226 then 0x8000192ef76ae3c5d15c8c1b15f2475c2ef else 0))) else (if j < 251 then (if j < 241 then (if j = 228 then 0x800018a6d26b26f4e5ac8899a65e63586ec else 0) else (if j = 241 then 0x803835653f861be74fbd6755c5c609637ff else 0)) else (if j < 264 then (if j = 251 then 0x803ff06f188777767d9671559b1be548912 else 0) else (if j = 264 then 0x803e05459f9ab7753dde69962ad7ff4b516 else 0)))) else (if j < 299 then (if j < 297 then (if j < 295 then (if j = 293 then 0x800017d91ba8a5286de092988959ec3eef0 else 0) else (if j = 295 then 0x800017a93aa668988d968ed8a931f1456e7 else 0)) else (if j < 298 then (if j = 297 then 0x8000174d6ca8e8689d6e8c581949f349ee2 else 0) else (if j = 298 then 0x8000170535ad668931a08f576961ee43af8 else 0))) else (if j < 301 then (if j < 300 then (if j = 299 then 0x800017656ba2616935d08e185941f7466e3 else 0) else (if j = 300 then 0x8000170d37aa5e49f5fe8fd7d955f740af6 else 0)) else (if j < 305 then (if j = 301 then 0x800017095ca2a64891d08e58393dfb45ae4 else 0) else (if j = 305 then 0x8000163168a221fa35d88c17991e0246af5 else 0))))) else (if j < 379 then (if j < 335 then (if j < 333 then (if j < 332 then (if j = 306 then 0x8000167d4bac152bc6258d57f92201432f8 else 0) else (if j = 332 then 0x80001771779c63f9b18f8ad8c901f94aae6 else 0)) else (if j < 334 then (if j = 333 then 0x800016a93ca8a16ad9ac8cd79919f445306 else 0) else (if j = 334 then 0x80001651769b246a959c8997f8e2044a6f7 else 0))) else (if j < 349 then (if j < 336 then (if j = 335 then 0x80001715769e9c2ac1d98bd888f9fd482ef else 0) else (if j = 336 then 0x800015e963a8589c91d589972905ff48f05 else 0)) else (if j < 351 then (if j = 349 then 0x800b852a229b193ffc94805c28520c64e8c else 0) else (if j = 351 then 0x800015cdfb9764bd6c8a8599b8c2204e6ca else 0)))) else (if j < 383 then (if j < 381 then (if j < 380 then (if j = 379 then 0x800019be6883d9e56e2293e6d8f19b5421b else 0) else (if j = 380 then 0x800019d6946d5e35820398a7c8cda44ce16 else 0)) else (if j < 382 then (if j = 381 then 0x80001a12b4805c344df19767b8e1935320f else 0) else (if j = 382 then 0x800019d69c84da65b1cb90a7a909a356a03 else 0))) else (if j < 390 then (if j < 389 then (if j = 383 then 0x800019ced1705ff4ddc797a8c8d5a24de04 else 0) else (if j = 389 then 0x8000190a4c7e1b25f64c9266e8ed9e52626 else 0)) else (if j < 391 then (if j = 390 then 0x8000192e5662a1269623986758d1ae49223 else 0) else (if j = 391 then 0x80001916a182dcd48621932848e98d54218 else 0)))))) else (if j < 431 then (if j < 423 then (if j < 396 then (if j < 394 then (if j < 393 then (if j = 392 then 0x8000180a5f7f9eb58e5591e788f99552e22 else 0) else (if j = 393 then 0x800018e2756962c5662d9a27a8d1994ae23 else 0)) else (if j < 395 then (if j = 394 then 0x8000198241725e26821795e688e5a650e1d else 0) else (if j = 395 then 0x800018f657911a25263e8ee6c9118c5c219 else 0))) else (if j < 415 then (if j < 397 then (if j = 396 then 0x800019027b7f9bb622058f67c905a554610 else 0) else (if j = 397 then 0x800019228561a315a61697a828999951a18 else 0)) else (if j < 421 then (if j = 415 then 0x8000193a307f646751667c232911f38259d else 0) else (if j = 421 then 0x8000158d849c45eb0b895b9c98262aca16c else 0)))) else (if j < 427 then (if j < 425 then (if j < 424 then (if j = 423 then 0x8034b797ff606095753486745889a369137 else 0) else (if j = 424 then 0x803466c3ff58e2658d6487b4d89d9d6992a else 0)) else (if j < 426 then (if j = 425 then 0x803577abff5b5ff61d248636389d9963538 else 0) else (if j = 426 then 0x8036576bff5ddf56213389b6b89da164914 else 0))) else (if j < 429 then (if j < 428 then (if j = 427 then 0x803627d3ff65df557d208a3688959c64d1a else 0) else (if j = 428 then 0x8035977fff60a094d16389f58895a06a910 else 0)) else (if j < 430 then (if j = 429 then 0x8035e6fbff54e086894688f738b19b62918 else 0) else (if j = 430 then 0x8036077bff5d6035f12e89f778a5936251c else 0))))) else (if j < 711 then (if j < 436 then (if j < 433 then (if j < 432 then (if j = 431 then 0x803656dfff60a10585578d3778ad98658fc else 0) else (if j = 432 then 0x803807d7ff5d9cc6f10d8bb988a59e5c902 else 0)) else (if j < 434 then (if j = 433 then 0x8036c783ff4d9f062d718ab858a999654f9 else 0) else (if j = 434 then 0x80379847ff56dd35f1458b39389993620ff else 0))) else (if j < 630 then (if j < 437 then (if j = 436 then 0x8037f797ff67de44f15c8df858a59d65ce5 else 0) else (if j = 437 then 0x80394767ff66dc365d318f39e8ada45f4da else 0)) else (if j < 631 then (if j = 630 then 0x800019dd315564a842b0a0d3154e718766c else 0) else (if j = 631 then 0x80001ae51a3ae839be56a291b536828726f else 0)))) else (if j < 769 then (if j < 764 then (if j < 763 then (if j = 711 then 0x803ffd6d4d52239522906cb157f15887dc9 else 0) else (if j = 763 then 0x803e2ffdd61864f49e5364ef188178861d0 else 0)) else (if j < 765 then (if j = 764 then 0x8036bffe2400a3450a66672b686dab86dd1 else 0) else (if j = 765 then 0x80338ffe270424e51a3568e8e899b6885d5 else 0))) else (if j < 772 then (if j < 770 then (if j = 769 then 0x803fff799b25e074ceb866b178156e89db9 else 0) else (if j = 770 then 0x803ffcf57f4a9e95c2c2667197c17e885c3 else 0)) else (if j < 775 then (if j = 772 then 0x803fff29b82220b5b27f64eef8b9758f1a3 else 0) else (if j < 776 then (if j = 775 then 0x803ffe7da74762742a6c692f5839548fdc9 else 0) else (if j = 776 then 0x803ffec1dc2a5e34feaa5eb00821838e1c7 else 0))))))))

private theorem pass000 :
    segment (fun k => checkPair 63 oHint uHint (63+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 63 oHint uHint (63+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 63 oHint uHint (63+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 63 oHint uHint (63+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 63 oHint uHint (63+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 63 oHint uHint (63+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 63 oHint uHint (63+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 63 oHint uHint (63+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 63 oHint uHint (63+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 63 oHint uHint (63+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 63 oHint uHint (63+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 63 oHint uHint (63+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 63 oHint uHint (63+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 63 oHint uHint (63+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 63 oHint uHint (63+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 63 oHint uHint (63+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 63 oHint uHint (63+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 63 oHint uHint (63+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 63 oHint uHint (63+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 63 oHint uHint (63+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 63 oHint uHint (63+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 63 oHint uHint (63+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 63 oHint uHint (63+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 63 oHint uHint (63+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 63 oHint uHint (63+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 63 oHint uHint (63+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 63 oHint uHint (63+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 63 oHint uHint (63+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 63 oHint uHint (63+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 63 oHint uHint (63+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 63 oHint uHint (63+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 63 oHint uHint (63+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 63 oHint uHint (63+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 63 oHint uHint (63+k)) 528 16 := by
  decide +kernel


private theorem pass544 :
    segment (fun k => checkPair 63 oHint uHint (63+k)) 544 16 := by
  decide +kernel


private theorem pass560 :
    segment (fun k => checkPair 63 oHint uHint (63+k)) 560 16 := by
  decide +kernel


private theorem pass576 :
    segment (fun k => checkPair 63 oHint uHint (63+k)) 576 16 := by
  decide +kernel


private theorem pass592 :
    segment (fun k => checkPair 63 oHint uHint (63+k)) 592 16 := by
  decide +kernel


private theorem pass608 :
    segment (fun k => checkPair 63 oHint uHint (63+k)) 608 16 := by
  decide +kernel


private theorem pass624 :
    segment (fun k => checkPair 63 oHint uHint (63+k)) 624 16 := by
  decide +kernel


private theorem pass640 :
    segment (fun k => checkPair 63 oHint uHint (63+k)) 640 16 := by
  decide +kernel


private theorem pass656 :
    segment (fun k => checkPair 63 oHint uHint (63+k)) 656 16 := by
  decide +kernel


private theorem pass672 :
    segment (fun k => checkPair 63 oHint uHint (63+k)) 672 16 := by
  decide +kernel


private theorem pass688 :
    segment (fun k => checkPair 63 oHint uHint (63+k)) 688 16 := by
  decide +kernel


private theorem pass704 :
    segment (fun k => checkPair 63 oHint uHint (63+k)) 704 16 := by
  decide +kernel


theorem checked : Rows 63 64 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 (append_segment pass048 pass064))) (append_segment (append_segment pass080 (append_segment pass096 pass112)) (append_segment pass128 (append_segment pass144 pass160)))) (append_segment (append_segment (append_segment pass176 pass192) (append_segment pass208 (append_segment pass224 pass240))) (append_segment (append_segment pass256 (append_segment pass272 pass288)) (append_segment pass304 (append_segment pass320 pass336))))) (append_segment (append_segment (append_segment (append_segment pass352 pass368) (append_segment pass384 (append_segment pass400 pass416))) (append_segment (append_segment pass432 (append_segment pass448 pass464)) (append_segment pass480 (append_segment pass496 pass512)))) (append_segment (append_segment (append_segment pass528 (append_segment pass544 pass560)) (append_segment pass576 (append_segment pass592 pass608))) (append_segment (append_segment pass624 (append_segment pass640 pass656)) (append_segment pass672 (append_segment pass688 pass704))))))

end Row063

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
