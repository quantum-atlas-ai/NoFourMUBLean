import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row126

private def oHint (j : Nat) : Nat := (if j < 440 then (if j < 409 then (if j < 406 then (if j < 404 then (if j = 403 then 0x50ad0819c8d56cc5a4b63ad8c9cbff46dee else 0) else (if j < 405 then (if j = 404 then 0x50ee3815d8db2d25689a3559b97fff48601 else 0) else (if j = 405 then 0x4bad4851bcd9ead5fcaf36587a03ff42e05 else 0))) else (if j < 407 then (if j = 406 then 0x4bae5879c0dfacb564922d99d9f3ff43e10 else 0) else (if j < 408 then (if j = 407 then 0x4d2d4879aed9ed8578a933599a3bff429f1 else 0) else (if j = 408 then 0x4aec28a99ad76b45c8ca37983a7bff415ec else 0)))) else (if j < 412 then (if j < 410 then (if j = 409 then 0x4eecc829b9deaa25b8c5379a99a7ff415fa else 0) else (if j < 411 then (if j = 410 then 0x4f2e3819cfe46ae574a1301bd95bff42612 else 0) else (if j = 411 then 0x496c789999e32925d0c331da4a1fff3da04 else 0))) else (if j < 414 then (if j < 413 then (if j = 412 then 0x492b788999dea7564cd739d8ca2fff3d5fa else 0) else (if j = 413 then 0x442b691571e227f634cc32582ad3ff3c1fc else 0)) else (if j < 415 then (if j = 414 then 0x4aabf85599ddaa062cc437d9da33ff3c9f4 else 0) else (if j = 415 then 0x4bedd829b8e1eda5888f2ddbf9fbff3ca08 else 0))))) else (if j < 665 then (if j < 661 then (if j < 659 then (if j = 440 then 0x2da2fa607134f7248398978c22f7d90f7ff else 0) else (if j < 660 then (if j = 659 then 0x4f52676791750d65ce733a2576d60d3abff else 0) else (if j = 660 then 0x5711681b8a668ed5de6d39684671fe3a3ff else 0))) else (if j < 663 then (if j < 662 then (if j = 661 then 0x5a5147d766738d855ea33ce6a61df644fff else 0) else (if j = 662 then 0x47d2b76fb2794bf50e8430a4076a233b3ff else 0)) else (if j < 664 then (if j = 663 then 0x4e125757907bcb253aa6392446e60641bff else 0) else (if j = 664 then 0x4f9247cf99700db54681352626f60c3bbff else 0)))) else (if j < 668 then (if j < 666 then (if j = 665 then 0x4b5117abb7728cc5aa562e65f71e3535bff else 0) else (if j < 667 then (if j = 666 then 0x4b1127c7b272cac5867f2ea6672e2436bff else 0) else (if j = 667 then 0x5010d82fb0688d355e742de807061a363ff else 0))) else (if j < 670 then (if j < 669 then (if j = 668 then 0x559037cf8f6e0d96066535e7f6761638bff else 0) else (if j = 669 then 0x5650f7a7707b8bb4cec538e5265dff48bff else 0)) else (if j < 671 then (if j = 670 then 0x4c51079f708c0d72f2df29258782183e3ff else 0) else (if j = 671 then 0x608fe7674073d1e49ad038e915adfa457ff else 0))))))

private def uHint (j : Nat) : Nat := (if j < 469 then (if j < 159 then (if j < 145 then (if j < 135 then (if j < 130 then (if j < 129 then (if j = 128 then 0x8000184a7e771bbab52d852315ae89759f4 else 0) else (if j = 129 then 0x800017ee6e8bdd69d52085a315ce8378de0 else 0)) else (if j < 133 then (if j = 130 then 0x800017b653805c999d91856475ee85709e3 else 0) else (if j < 134 then (if j = 133 then 0x800018963a8517771a4f94e777addf5fdf1 else 0) else (if j = 134 then 0x8000198665941725ce0095e7d74dfd601e5 else 0)))) else (if j < 137 then (if j < 136 then (if j = 135 then 0x800018528b8c1197ae2b926897f9dc5c1e9 else 0) else (if j = 136 then 0x8000171a5e7995393a5692a86839bd5edeb else 0)) else (if j < 138 then (if j = 137 then 0x800017ce2e9518979a1a93a72809d5629e4 else 0) else (if j < 144 then (if j = 138 then 0x800018528b9f559689e591a807c9eb629de else 0) else (if j = 144 then 0x800015726d48e239a68855a94366bd9de07 else 0))))) else (if j < 153 then (if j < 147 then (if j < 146 then (if j = 145 then 0x8000161a4541a4488acd5729336ebe9e5fd else 0) else (if j = 146 then 0x800014f2795e63e912515868b376b09b219 else 0)) else (if j < 149 then (if j = 147 then 0x800014da3153e679868457e8c342c29ce0e else 0) else (if j < 152 then (if j = 149 then 0x8000164e5b5ba36882515aa85402a39860c else 0) else (if j = 152 then 0x8000189a58855c7941588a23f5fe7d709dc else 0)))) else (if j < 156 then (if j < 154 then (if j = 153 then 0x800018566d94d967f99c8925d6665e68de5 else 0) else (if j < 155 then (if j = 154 then 0x80001946698957575dd88da6e6824f609ec else 0) else (if j = 155 then 0x800018be35955c8775a68d65766a696a9c6 else 0))) else (if j < 157 then (if j = 156 then 0x800019ee278756b57e7a90e8d6f241561da else 0) else (if j < 158 then (if j = 157 then 0x8000195e3a7c9946e2328da78686565ede1 else 0) else (if j = 158 then 0x8000184a248c1d2815c689e546427a6b9cc else 0)))))) else (if j < 193 then (if j < 164 then (if j < 161 then (if j < 160 then (if j = 159 then 0x800018ee597519e8b1ce88a5c65657675fa else 0) else (if j = 160 then 0x800018867d82991881aa8826362a5c689f7 else 0)) else (if j < 162 then (if j = 161 then 0x8000190242861d47c1a58e25962a696c1cd else 0) else (if j < 163 then (if j = 162 then 0x800018d6478d59868a188be7d69e50601dd else 0) else (if j = 163 then 0x800018ca048fdc86722a8c6706ae5d63dc6 else 0)))) else (if j < 190 then (if j < 189 then (if j = 164 then 0x8000197a30909b6641ef9066e6be4463dce else 0) else (if j = 189 then 0x8000187e697cd518561e95a877d5db5d9e1 else 0)) else (if j < 191 then (if j = 190 then 0x800018669f92d217fddc93a8b805e25ddd6 else 0) else (if j < 192 then (if j = 191 then 0x80001702378b9928fe0b9367984dbf63ddd else 0) else (if j = 192 then 0x800018967a8a9796d60793e89775e761de4 else 0))))) else (if j < 384 then (if j < 207 then (if j < 194 then (if j = 193 then 0x800016ce8294557866078f289871b2635e7 else 0) else (if j = 194 then 0x8000180a9187967855d29368f7e9d0621d9 else 0)) else (if j < 238 then (if j = 207 then 0x803608ad5a5039a70de0671cb50fff7b963 else 0) else (if j < 272 then (if j = 238 then 0x80001abe1e6eddb7b5b48b5ca4d299b496a else 0) else (if j = 272 then 0x8000189d729c073bee8ba31a09853e7d247 else 0)))) else (if j < 387 then (if j < 385 then (if j = 384 then 0x800015c9258aed38664d581099ba7197658 else 0) else (if j < 386 then (if j = 385 then 0x80001685698da727f24d5b9329967191645 else 0) else (if j = 386 then 0x800015196c8d27e926505991099e7f94e50 else 0))) else (if j < 388 then (if j = 387 then 0x800015dd8b98a508ba1a5b52a98e7c92a3e else 0) else (if j < 466 then (if j = 388 then 0x800015310690ea0a2241551029d27497a63 else 0) else (if j = 466 then 0x8000157177962727867e595189a6879264a else 0))))))) else (if j < 591 then (if j < 516 then (if j < 511 then (if j < 471 then (if j < 470 then (if j = 469 then 0x800015d9789da1687e645892c9a28490644 else 0) else (if j = 470 then 0x800014f18b926238d2975911b9968d90a4e else 0)) else (if j < 472 then (if j = 471 then 0x800014a9b29ee1c8a6615a91d98a9391a3e else 0) else (if j < 510 then (if j = 472 then 0x800015612c9d632a623c551169ce7c93e57 else 0) else (if j = 510 then 0x803ffb84dfab4f3ab1f9a9dee522f049a08 else 0)))) else (if j < 513 then (if j < 512 then (if j = 511 then 0x8000188a6f5be2ed946da66825b2ba7cccf else 0) else (if j = 512 then 0x800018268557219f103ba6e935aad0778be else 0)) else (if j < 514 then (if j = 513 then 0x80001936565861fb74ffa5a6b5caa8838da else 0) else (if j < 515 then (if j = 514 then 0x800019e6455f1eb8d1a6a3e5660e7a88102 else 0) else (if j = 515 then 0x80001a1e51532499194ea8a675da8f860de else 0))))) else (if j < 585 then (if j < 518 then (if j < 517 then (if j = 516 then 0x800018fe6d4c663c24b8a827e5b6bd7fcbb else 0) else (if j = 517 then 0x800019ba4b57668af8c4aa670596ad824d0 else 0)) else (if j < 519 then (if j = 518 then 0x8000194a625aa69b68a0a82805aead7d4d6 else 0) else (if j < 584 then (if j = 519 then 0x80001a92455760f74dd6a6e4c616698bd00 else 0) else (if j = 584 then 0x800b16e64878196ffc8896a546769579d3d else 0)))) else (if j < 588 then (if j < 586 then (if j = 585 then 0x8000172e68651e5ff057a16735aad57dcd5 else 0) else (if j < 587 then (if j = 586 then 0x8003b79673669e9ffc26a26745cac97a8e0 else 0) else (if j = 587 then 0x800f66e23880132ffcdc92e456ca8177d61 else 0))) else (if j < 589 then (if j = 588 then 0x8007176a7066db1ffc6b9e271612bc774fb else 0) else (if j < 590 then (if j = 589 then 0x8000187a3b6addccf4e2a0e5f5c6ae824fa else 0) else (if j = 590 then 0x800018aa3f67222d7c7aa526658ac1810e1 else 0)))))) else (if j < 612 then (if j < 597 then (if j < 594 then (if j < 593 then (if j = 591 then 0x80001892695de34e682da868157ed07b8c3 else 0) else (if j = 593 then 0x800477c648709a4ffc619d26d602b378110 else 0)) else (if j < 595 then (if j = 594 then 0x80001836555aa2ed04c5a266c5cabd81cd9 else 0) else (if j < 596 then (if j = 595 then 0x800019322364a0db7d11a3e545b2aa85cf3 else 0) else (if j = 596 then 0x800019623e63a30a810ba4e655d29682cf8 else 0)))) else (if j < 609 then (if j < 598 then (if j = 597 then 0x800018ea415ca50add0da32695ee9e820ee else 0) else (if j < 608 then (if j = 598 then 0x800019ce3056a1a8f5aba364d61e838a0f8 else 0) else (if j = 608 then 0x800016a61a9325c885729264797a476094c else 0))) else (if j < 610 then (if j = 609 then 0x80001829e38966784d7296a33962455cd65 else 0) else (if j < 611 then (if j = 610 then 0x8000171e5d9aa0d7159b9222d96e3f64965 else 0) else (if j = 611 then 0x8000179e388de1e7e98e94e389523c61964 else 0))))) else (if j < 617 then (if j < 614 then (if j < 613 then (if j = 612 then 0x80001656269de1797d539265898a3761143 else 0) else (if j = 613 then 0x800017166db2dc57bd4890e3799e3562d64 else 0)) else (if j < 615 then (if j = 614 then 0x8000184e67a3db475d6494a2d96a316117a else 0) else (if j < 616 then (if j = 615 then 0x800018f2719c9f85a97994a1495e3d6058d else 0) else (if j = 616 then 0x80001806229ba4e7e92293e3f982465a965 else 0)))) else (if j < 705 then (if j < 658 then (if j = 617 then 0x800018a20e8ba716798a93e199aa2d5f189 else 0) else (if j < 703 then (if j = 658 then 0x800016fd5a436a3cca01882184ab8777539 else 0) else (if j = 703 then 0x803864ca566fd74dedc989d3448a4dffd3b else 0))) else (if j < 706 then (if j = 705 then 0x803968bdd64fd7ed11fb9093948e41ffd26 else 0) else (if j < 745 then (if j = 706 then 0x80399e7486501c7b1a0f9654d45e2bffd1a else 0) else (if j = 745 then 0x8038290d3075d83cd5ff8cd4247241ffd2f else 0))))))))

private theorem pass000 :
    segment (fun k => checkPair 126 oHint uHint (126+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 126 oHint uHint (126+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 126 oHint uHint (126+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 126 oHint uHint (126+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 126 oHint uHint (126+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 126 oHint uHint (126+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 126 oHint uHint (126+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 126 oHint uHint (126+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 126 oHint uHint (126+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 126 oHint uHint (126+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 126 oHint uHint (126+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 126 oHint uHint (126+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 126 oHint uHint (126+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 126 oHint uHint (126+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 126 oHint uHint (126+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 126 oHint uHint (126+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 126 oHint uHint (126+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 126 oHint uHint (126+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 126 oHint uHint (126+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 126 oHint uHint (126+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 126 oHint uHint (126+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 126 oHint uHint (126+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 126 oHint uHint (126+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 126 oHint uHint (126+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 126 oHint uHint (126+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 126 oHint uHint (126+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 126 oHint uHint (126+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 126 oHint uHint (126+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 126 oHint uHint (126+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 126 oHint uHint (126+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 126 oHint uHint (126+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 126 oHint uHint (126+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 126 oHint uHint (126+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 126 oHint uHint (126+k)) 528 16 := by
  decide +kernel


private theorem pass544 :
    segment (fun k => checkPair 126 oHint uHint (126+k)) 544 16 := by
  decide +kernel


private theorem pass560 :
    segment (fun k => checkPair 126 oHint uHint (126+k)) 560 16 := by
  decide +kernel


private theorem pass576 :
    segment (fun k => checkPair 126 oHint uHint (126+k)) 576 16 := by
  decide +kernel


private theorem pass592 :
    segment (fun k => checkPair 126 oHint uHint (126+k)) 592 16 := by
  decide +kernel


private theorem pass608 :
    segment (fun k => checkPair 126 oHint uHint (126+k)) 608 16 := by
  decide +kernel


private theorem pass624 :
    segment (fun k => checkPair 126 oHint uHint (126+k)) 624 16 := by
  decide +kernel


private theorem pass640 :
    segment (fun k => checkPair 126 oHint uHint (126+k)) 640 16 := by
  decide +kernel


private theorem pass656 :
    segment (fun k => checkPair 126 oHint uHint (126+k)) 656 1 := by
  decide +kernel


theorem checked : Rows 126 127 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 (append_segment pass048 pass064))) (append_segment (append_segment pass080 pass096) (append_segment pass112 (append_segment pass128 pass144)))) (append_segment (append_segment (append_segment pass160 pass176) (append_segment pass192 (append_segment pass208 pass224))) (append_segment (append_segment pass240 (append_segment pass256 pass272)) (append_segment pass288 (append_segment pass304 pass320))))) (append_segment (append_segment (append_segment (append_segment pass336 pass352) (append_segment pass368 (append_segment pass384 pass400))) (append_segment (append_segment pass416 pass432) (append_segment pass448 (append_segment pass464 pass480)))) (append_segment (append_segment (append_segment pass496 pass512) (append_segment pass528 (append_segment pass544 pass560))) (append_segment (append_segment pass576 (append_segment pass592 pass608)) (append_segment pass624 (append_segment pass640 pass656))))))

end Row126

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
