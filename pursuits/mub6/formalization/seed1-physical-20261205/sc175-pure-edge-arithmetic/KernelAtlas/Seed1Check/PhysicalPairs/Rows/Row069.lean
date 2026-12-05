import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row069

private def oHint (j : Nat) : Nat := (if j < 491 then (if j < 213 then (if j < 210 then (if j < 208 then (if j = 207 then 0x70449323c4760058bb754d3b815d7c4f3ff else 0) else (if j < 209 then (if j = 208 then 0x714503a3b36fc3b81b7042fc81c55e56fff else 0) else (if j = 209 then 0x74c6732bac81c0189b655d3a0141a84dfb8 else 0))) else (if j < 211 then (if j = 210 then 0x7542f2fbdb784017df994bff20c57d4cff9 else 0) else (if j < 212 then (if j = 211 then 0x7882b343ad71420897854bfc817191463ff else 0) else (if j = 212 then 0x7dc2430bb8700427b3a43cbff1b96b4d3fc else 0)))) else (if j < 487 then (if j < 214 then (if j = 213 then 0x7e442353b07e0017df94583d40e9b6473b9 else 0) else (if j < 292 then (if j = 214 then 0x8741f3c7ad6d4017abcf3cbee1ada543ffb else 0) else (if j = 292 then 0x89801377c26744b7ef884d3f7141d22ebf4 else 0))) else (if j < 489 then (if j < 488 then (if j = 487 then 0xb95d385177ffe305d4df2a19ca132674e3a else 0) else (if j = 488 then 0xb75cf81982ffe26604e02e988a172b79624 else 0)) else (if j < 490 then (if j = 489 then 0xb99e782d6cffe24600f428da49c32b75245 else 0) else (if j = 490 then 0xbb1e583553ffe5863cc829d93a332d73a3b else 0))))) else (if j < 497 then (if j < 494 then (if j < 492 then (if j = 491 then 0xb89e478173ffe3c654ea2ed8f9bb447462f else 0) else (if j < 493 then (if j = 492 then 0xb91e57d16effe125fd1d2cd929bb3f79e23 else 0) else (if j = 493 then 0xbb9f182551ffe3b60cf727d91a1f3378232 else 0))) else (if j < 495 then (if j = 494 then 0xbc9ee7cd4fffe3661114299989d7497422f else 0) else (if j < 496 then (if j = 495 then 0xbb9e07b158ffe51640ec2d985a37447461f else 0) else (if j = 496 then 0xbdddd8554affe405d8fb27d8ca7b3577222 else 0)))) else (if j < 500 then (if j < 498 then (if j = 497 then 0xba5e17955dffe3d654fc2fd79a23487960e else 0) else (if j < 499 then (if j = 498 then 0xbc2067a935ffe56668ff2959c9b74571644 else 0) else (if j = 499 then 0xbf1fc82124ffe5a61d032519da173d72a40 else 0))) else (if j < 502 then (if j < 501 then (if j = 500 then 0xbcdf97293fffe5c6890a2e1859d76271e20 else 0) else (if j = 501 then 0xbd9fc7992effe6e67cee2ad82a334d73a28 else 0)) else (if j < 510 then (if j = 502 then 0xbe9fc7cd27ffe43635262998aa0b5177a1a else 0) else (if j = 510 then 0xd6a9e2f2a51c3ead2cf5006f119bd1d8976 else 0))))))

private def uHint (j : Nat) : Nat := (if j < 331 then (if j < 252 then (if j < 189 then (if j < 136 then (if j < 95 then (if j < 91 then (if j = 89 then 0x8000159e7c5a2d3989825da61cd91797177 else 0) else (if j < 92 then (if j = 91 then 0x80001626425a6d3a7d5f5de53cc92799d6e else 0) else (if j = 92 then 0x800016967146ee897d8b60251ce52798d64 else 0))) else (if j < 133 then (if j = 95 then 0x8000163e7a4fb01a05395c657d112099965 else 0) else (if j < 135 then (if j = 133 then 0x80370609545621fffdb24f9939fd5fe91b1 else 0) else (if j = 135 then 0x8036462597589d4ffdaa4f18e9c568e71c2 else 0)))) else (if j < 166 then (if j < 137 then (if j = 136 then 0x8035f5b5894d5fcffdd9539949b16ce11c5 else 0) else (if j < 165 then (if j = 137 then 0x803795d53062a26ffda9525959a55deb5b3 else 0) else (if j = 165 then 0x8000190cda74e1f91ea856e6e5fdf698264 else 0))) else (if j < 167 then (if j = 166 then 0x80001749786024397e9251264656039a658 else 0) else (if j < 168 then (if j = 167 then 0x80001589a871a47a6a4f54659652119e23b else 0) else (if j = 168 then 0x800014562f55268a865e50650682229f62f else 0))))) else (if j < 244 then (if j < 193 then (if j < 190 then (if j = 189 then 0x803616b98a4c9f5ffda1511909ed64e2dc4 else 0) else (if j < 191 then (if j = 190 then 0x8036a6b5955bdcaffd8250d8c9a561e7dc9 else 0) else (if j = 191 then 0x803775ed4759a21ffdb7555929895fe6dbf else 0))) else (if j < 194 then (if j = 193 then 0x803735957c5e1f0ffdb65598692d71e91c5 else 0) else (if j < 242 then (if j = 194 then 0x8036d6c591501edffd915418499163e6dca else 0) else (if j = 242 then 0x80001b2c727ae1a7b2cf592765e9ed93274 else 0)))) else (if j < 247 then (if j < 245 then (if j = 244 then 0x800017594178a419168055a626520397a55 else 0) else (if j < 246 then (if j = 245 then 0x800019b12063a1c87ea853e6e651f396a62 else 0) else (if j = 246 then 0x8000165e0b4c65998271506596a6119b240 else 0))) else (if j < 248 then (if j = 247 then 0x8000169da868a5d95a5a52a5b68a1199644 else 0) else (if j < 250 then (if j = 248 then 0x8000149e0b6ba59a4a345564f68e239ca25 else 0) else (if j = 250 then 0x800016b5c0596589fa555025c67e109da40 else 0)))))) else (if j < 284 then (if j < 261 then (if j < 256 then (if j < 254 then (if j = 252 then 0x800018c8c4776529727d54e6a6120398e5b else 0) else (if j < 255 then (if j = 254 then 0x80001a904c7064c8e6c653e735e9fb96a70 else 0) else (if j = 255 then 0x80001968df64a5b94a845126b63a0299a5b else 0))) else (if j < 258 then (if j = 256 then 0x80001d0c306760c782fe5767f5d9e99327a else 0) else (if j < 259 then (if j = 258 then 0x80001b58655be548becd50674615fb9726f else 0) else (if j = 259 then 0x800019cd0d6ae3d7c6a5562695e21490e70 else 0)))) else (if j < 281 then (if j < 263 then (if j = 261 then 0x800018d98f50e478ce7950e656960098a51 else 0) else (if j < 279 then (if j = 263 then 0x80001cdc8a4b6447c2d852677619f893e71 else 0) else (if j = 279 then 0x800017aa3e9192bacdbb7628d9f4fca2d92 else 0))) else (if j < 282 then (if j = 281 then 0x80001971bf93d9d919bb7867393d3ba2d95 else 0) else (if j < 283 then (if j = 282 then 0x80001846368955598de1776809f509a2d8e else 0) else (if j = 283 then 0x800018b2717a4f2b49bc792949b4e6a599b else 0))))) else (if j < 321 then (if j < 311 then (if j < 285 then (if j = 284 then 0x800017fa2b8c197a199079e879c9049e99f else 0) else (if j < 291 then (if j = 285 then 0x800018f231871be8c58e7c27c9b9159b9a0 else 0) else (if j = 291 then 0x80001912387f940b058c7b2869b8e5a51a4 else 0))) else (if j < 312 then (if j = 311 then 0x80001a227e7945fe512b7ca9089d16a65a2 else 0) else (if j < 320 then (if j = 312 then 0x800017da478d534c095e796949a0efa19a5 else 0) else (if j = 320 then 0x803ff3825283575fed4eac56d8fa5152604 else 0)))) else (if j < 325 then (if j < 322 then (if j = 321 then 0x803ff515e48d1d7cf188aa58b9123b52dfd else 0) else (if j < 323 then (if j = 322 then 0x803ff3c9e19ada6e3d86aed7d8d653531ed else 0) else (if j = 323 then 0x803ed52a2897156ffcd9a918a8726951602 else 0))) else (if j < 326 then (if j = 325 then 0x803ff4765f8b929ef16ea596b91e6e561ee else 0) else (if j < 327 then (if j = 326 then 0x803ff551e19a998b91dea8d829165a581d9 else 0) else (if j = 327 then 0x803ff3adc2a9980dedabac5808e26e551cf else 0))))))) else (if j < 596 then (if j < 514 then (if j < 416 then (if j < 369 then (if j < 366 then (if j = 331 then 0x803ff599f2a314dd2d7ba398a8f27c555d6 else 0) else (if j < 368 then (if j = 366 then 0x80001955aa589dba1e3f8198e8f56d9e649 else 0) else (if j = 368 then 0x8000191d8d595eb9ee657e5909315e9d257 else 0))) else (if j < 370 then (if j = 369 then 0x80001a355156dd3986997dd9b9813b9a26c else 0) else (if j < 397 then (if j = 370 then 0x80001a351c639e2926a77b5ac9852e98277 else 0) else (if j = 397 then 0x803ff3c63f725c197ee4cda4a6e6256f8e2 else 0)))) else (if j < 511 then (if j < 417 then (if j = 416 then 0x803ff3a2119897fc7a02a65709aa6558dc0 else 0) else (if j < 419 then (if j = 417 then 0x803ff332489c507ee5b5a756092e7d591cf else 0) else (if j = 419 then 0x803ff2de06a8944fed5ba7d7a90a8a521cb else 0))) else (if j < 512 then (if j = 511 then 0x803f881b8a5da33006c43f7f65d1227ae90 else 0) else (if j < 513 then (if j = 512 then 0x803f462bce5bef134d744ffff5793274269 else 0) else (if j = 513 then 0x803d895b355c92a007d33a3c1601367e2a9 else 0))))) else (if j < 536 then (if j < 517 then (if j < 515 then (if j = 514 then 0x80399963116a4d9043ff4076f6115b816a9 else 0) else (if j < 516 then (if j = 515 then 0x80382973035d5c80076045b616555d81295 else 0) else (if j = 516 then 0x803f589b6b4827a006d33ffe65d12a7ae97 else 0))) else (if j < 518 then (if j = 517 then 0x803a590f2257654006e74379b615417ea9d else 0) else (if j < 519 then (if j = 518 then 0x803c180b6862ac00064a49fb85c93d7ca86 else 0) else (if j = 519 then 0x8037f9bf036014a007be41b4964167836ad else 0)))) else (if j < 589 then (if j < 584 then (if j = 536 then 0x803ff31f0ece61349db923a7fe753279e3c else 0) else (if j < 585 then (if j = 584 then 0x803e15bbab7454273e014b7ff5ad2b73a71 else 0) else (if j = 585 then 0x803fb76b616b4ac3db713f3ff5bd2177a95 else 0))) else (if j < 594 then (if j = 589 then 0x803a784709778572afff43b9c5dd4c7ce9c else 0) else (if j < 595 then (if j = 594 then 0x803ff87b4f5559709f7d3b7f3599277a6aa else 0) else (if j = 595 then 0x803b1902fa63cef10fff3bfa35e5407eeb9 else 0)))))) else (if j < 679 then (if j < 672 then (if j < 630 then (if j < 597 then (if j = 596 then 0x803858d3106a1b50075b46f766115480697 else 0) else (if j < 598 then (if j = 597 then 0x803a988324602200071947f965c54d7e696 else 0) else (if j = 598 then 0x803bb9ab055b11a023ff3ab885e95181ebb else 0))) else (if j < 631 then (if j = 630 then 0x800018a25451a144e6f786ea24e2095d28f else 0) else (if j < 632 then (if j = 631 then 0x800019a259392535ea938b6a04ea1358284 else 0) else (if j = 632 then 0x800016d24563d977f2e484692505f864e92 else 0)))) else (if j < 676 then (if j < 673 then (if j = 672 then 0x800018c6e63fd717ea7e4da14de0cc92e29 else 0) else (if j < 674 then (if j = 673 then 0x80001b8ad82e9c662e4153629e10c18be13 else 0) else (if j = 674 then 0x800018fef04bd7670a6c4be1fe04c292a26 else 0))) else (if j < 677 then (if j = 676 then 0x8000177adf5513d85e9746e0bddccd9763c else 0) else (if j < 678 then (if j = 677 then 0x80001a06f03a16b6f6804a21fe54b591a29 else 0) else (if j = 678 then 0x80001d4ea81dde85be4155e2ae04c689210 else 0))))) else (if j < 698 then (if j < 683 then (if j < 680 then (if j = 679 then 0x80001a06ac3e1a076a644fe1bdc0d38fa24 else 0) else (if j < 681 then (if j = 680 then 0x80001bb2b82c18d68a814c624e44ba8e225 else 0) else (if j = 681 then 0x80001a26c1491a867a524e627de4ca8ea21 else 0))) else (if j < 684 then (if j = 683 then 0x8000180ad25e14f78a8445e1adf4c695238 else 0) else (if j < 685 then (if j = 684 then 0x80001e6a52161ea5e66456628dccd088a15 else 0) else (if j = 685 then 0x800018969b5656f7ea7f49616dacd693a36 else 0)))) else (if j < 714 then (if j < 710 then (if j = 698 then 0x80001df22235de152e63c4a4f465f45922c else 0) else (if j < 713 then (if j = 710 then 0x803ff8cd2faea15795df2966ad0d906c670 else 0) else (if j = 713 then 0x80001cba7537dc55726650631df8c68aa1d else 0))) else (if j < 716 then (if j < 715 then (if j = 714 then 0x80052ffdfa13e275464d62627ca91182a05 else 0) else (if j = 715 then 0x800018a686611537ae914521edc4d093e3f else 0)) else (if j < 718 then (if j = 716 then 0x800019f66d50d8d7726e4c21fda0dd90a2a else 0) else (if j = 718 then 0x80001afa324e19d6f2844d227d84dc8e62e else 0))))))))

private theorem pass000 :
    segment (fun k => checkPair 69 oHint uHint (69+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 69 oHint uHint (69+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 69 oHint uHint (69+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 69 oHint uHint (69+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 69 oHint uHint (69+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 69 oHint uHint (69+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 69 oHint uHint (69+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 69 oHint uHint (69+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 69 oHint uHint (69+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 69 oHint uHint (69+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 69 oHint uHint (69+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 69 oHint uHint (69+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 69 oHint uHint (69+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 69 oHint uHint (69+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 69 oHint uHint (69+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 69 oHint uHint (69+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 69 oHint uHint (69+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 69 oHint uHint (69+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 69 oHint uHint (69+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 69 oHint uHint (69+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 69 oHint uHint (69+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 69 oHint uHint (69+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 69 oHint uHint (69+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 69 oHint uHint (69+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 69 oHint uHint (69+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 69 oHint uHint (69+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 69 oHint uHint (69+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 69 oHint uHint (69+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 69 oHint uHint (69+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 69 oHint uHint (69+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 69 oHint uHint (69+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 69 oHint uHint (69+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 69 oHint uHint (69+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 69 oHint uHint (69+k)) 528 16 := by
  decide +kernel


private theorem pass544 :
    segment (fun k => checkPair 69 oHint uHint (69+k)) 544 16 := by
  decide +kernel


private theorem pass560 :
    segment (fun k => checkPair 69 oHint uHint (69+k)) 560 16 := by
  decide +kernel


private theorem pass576 :
    segment (fun k => checkPair 69 oHint uHint (69+k)) 576 16 := by
  decide +kernel


private theorem pass592 :
    segment (fun k => checkPair 69 oHint uHint (69+k)) 592 16 := by
  decide +kernel


private theorem pass608 :
    segment (fun k => checkPair 69 oHint uHint (69+k)) 608 16 := by
  decide +kernel


private theorem pass624 :
    segment (fun k => checkPair 69 oHint uHint (69+k)) 624 16 := by
  decide +kernel


private theorem pass640 :
    segment (fun k => checkPair 69 oHint uHint (69+k)) 640 16 := by
  decide +kernel


private theorem pass656 :
    segment (fun k => checkPair 69 oHint uHint (69+k)) 656 16 := by
  decide +kernel


private theorem pass672 :
    segment (fun k => checkPair 69 oHint uHint (69+k)) 672 16 := by
  decide +kernel


private theorem pass688 :
    segment (fun k => checkPair 69 oHint uHint (69+k)) 688 16 := by
  decide +kernel


private theorem pass704 :
    segment (fun k => checkPair 69 oHint uHint (69+k)) 704 10 := by
  decide +kernel


theorem checked : Rows 69 70 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 (append_segment pass048 pass064))) (append_segment (append_segment pass080 (append_segment pass096 pass112)) (append_segment pass128 (append_segment pass144 pass160)))) (append_segment (append_segment (append_segment pass176 pass192) (append_segment pass208 (append_segment pass224 pass240))) (append_segment (append_segment pass256 (append_segment pass272 pass288)) (append_segment pass304 (append_segment pass320 pass336))))) (append_segment (append_segment (append_segment (append_segment pass352 pass368) (append_segment pass384 (append_segment pass400 pass416))) (append_segment (append_segment pass432 (append_segment pass448 pass464)) (append_segment pass480 (append_segment pass496 pass512)))) (append_segment (append_segment (append_segment pass528 (append_segment pass544 pass560)) (append_segment pass576 (append_segment pass592 pass608))) (append_segment (append_segment pass624 (append_segment pass640 pass656)) (append_segment pass672 (append_segment pass688 pass704))))))

end Row069

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
