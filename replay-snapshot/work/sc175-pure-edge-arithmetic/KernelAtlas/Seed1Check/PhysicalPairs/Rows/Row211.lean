import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row211

private def oHint (j : Nat) : Nat := (if j < 644 then (if j < 495 then (if j < 491 then (if j < 489 then (if j < 488 then (if j = 487 then 0xbed61ffd3f95988a0c74ab50f3c600da9f2 else 0) else (if j = 488 then 0xbf15effd5890192a385db50e63e210da5df else 0)) else (if j < 490 then (if j = 489 then 0xc1962ffd2d90d9bad854b3d013fde5dd5e2 else 0) else (if j = 490 then 0xbf575ffd2d895b9a8068abd02409f6de9e8 else 0))) else (if j < 493 then (if j < 492 then (if j = 491 then 0xc5568ffd1d915b1b2838b8ce53c1f3de9e7 else 0) else (if j = 492 then 0xc9962ffd2f8e18bae46bc40d639dfbdfdc5 else 0)) else (if j < 494 then (if j = 493 then 0xc4d75ffd2f845acab87ab88e83f1f7e15ca else 0) else (if j = 494 then 0xcb177ffcfe9198eae08cb950134df0e15de else 0)))) else (if j < 499 then (if j < 497 then (if j < 496 then (if j = 495 then 0xc6d85ffd238fd8ba8089b40fe32a0bde5f0 else 0) else (if j = 496 then 0xc4d7bffd2f8d5829e4b6b09083760ededda else 0)) else (if j < 498 then (if j = 497 then 0xc917dffd338819aac079c08cf35e13e09cf else 0) else (if j = 498 then 0xc918affced861c2b806cb71013b9d3e3de0 else 0))) else (if j < 501 then (if j < 500 then (if j = 499 then 0xc898bffcfa87da5ad0a2b191238de5e41dc else 0) else (if j = 500 then 0xcf59bffce58a9a1b9082bd4f32e5f1e31ef else 0)) else (if j < 502 then (if j = 501 then 0xc8597ffd06815bcb088bb58f2389f6e39dc else 0) else (if j = 502 then 0xcf196ffcfb86191aecb7c00f3325fbe45c4 else 0))))) else (if j < 769 then (if j < 763 then (if j < 711 then (if j < 708 then (if j = 644 then 0x9372dcc4acd702847b98ffc651af8360639 else 0) else (if j = 708 then 0x97f34d00abc9c134ebb7ffc4818fa66a214 else 0)) else (if j < 712 then (if j = 711 then 0xbb08980e7a5ebff5b897e92be7ea6444c19 else 0) else (if j = 712 then 0xb4859796e24b3ff5cc99d2b278a2373d425 else 0))) else (if j < 765 then (if j < 764 then (if j = 763 then 0xc1ca58cea0557f866448ffe8f6ca8a3dc2b else 0) else (if j = 764 then 0xbecf698a235ffb76a09bffe39682854b066 else 0)) else (if j < 768 then (if j = 765 then 0xc00f39f6a83cfca6b872ffe4f60aa043870 else 0) else (if j = 768 then 0xbe08a852dc4e3ff6803bf3ad974e6738429 else 0)))) else (if j < 773 then (if j < 771 then (if j < 770 then (if j = 769 then 0xc20c18fdfe6a7f45e0a8ffe6074a774b418 else 0) else (if j = 770 then 0xbfc9a8ae87517ff63879f5ebb7ba4d4041d else 0)) else (if j < 772 then (if j = 771 then 0xbe4a47b6b64dbff6349ce56e87aa6140023 else 0) else (if j = 772 then 0xc3cc0842b6477ff69c7afd69f6d6933bc1f else 0))) else (if j < 775 then (if j < 774 then (if j = 773 then 0xc30ad88ad0447ff6e847fc6cf71a5f3682b else 0) else (if j = 774 then 0xbd8798030b3d3ff6b859e732a7c24232029 else 0)) else (if j < 776 then (if j = 775 then 0xc2cbb8267b5afff5f893efaaf71e7b46822 else 0) else (if j < 777 then (if j = 776 then 0xc38e69125558be06a87bffe7b6c26a45843 else 0) else (if j = 777 then 0xc20f799e974e7c86ec49ffe7760e7e4246e else 0)))))))

private def uHint (j : Nat) : Nat := (if j < 477 then (if j < 355 then (if j < 295 then (if j < 271 then (if j < 265 then (if j = 224 then 0x8000199e548a6445f55a8c2119b66860d68 else 0) else (if j < 269 then (if j = 265 then 0x800014fdd295a9189de178d6c7da5e8be32 else 0) else (if j = 269 then 0x80001801b266187a768d7257a72dbaae68b else 0))) else (if j < 289 then (if j < 287 then (if j = 271 then 0x800017598868dc0a6e9f6fd78759baade8e else 0) else (if j = 287 then 0x8000174d7b7817cae2997157573db7af291 else 0)) else (if j < 294 then (if j = 289 then 0x800016d9bf88d2fb0e7376579705c0ace86 else 0) else (if j = 294 then 0x803ff795768e8a4ce291ce0f3762b051e06 else 0)))) else (if j < 301 then (if j < 296 then (if j = 295 then 0x803ff7791a89928d3e6cd21067828d4ce13 else 0) else (if j < 297 then (if j = 296 then 0x803ff761638153ebe28ad6ce279a8252215 else 0) else (if j = 297 then 0x803ff77158920d6cb683da8d271a9951a21 else 0))) else (if j < 304 then (if j < 303 then (if j = 301 then 0x803ff5b55c8e4c8dbacbcc4f07ca9e52609 else 0) else (if j = 303 then 0x803ff6e1887eccadc28dc31087f6a94f60c else 0)) else (if j < 337 then (if j = 304 then 0x803ff789b078489d82a5d0cd976aa25062a else 0) else (if j = 337 then 0x803ff6a58e89c1af4ab9d20f76fea64aa36 else 0))))) else (if j < 399 then (if j < 358 then (if j < 356 then (if j = 355 then 0x8007b56e8d935cdff40172636915b99ada8 else 0) else (if j < 357 then (if j = 356 then 0x8001b6269b8d9bafa80171e3d93197a11a4 else 0) else (if j = 357 then 0x800015ea9e95196f3c3169a4d989a3a3d88 else 0))) else (if j < 366 then (if j < 359 then (if j = 358 then 0x80058556b2875a0ffc3c71a47905a79dda3 else 0) else (if j = 359 then 0x80001566848f1d7ed05d7263492da5a1d99 else 0)) else (if j < 398 then (if j = 366 then 0x8000186e668bd74a45457ee3e901779e59e else 0) else (if j = 398 then 0x800015a5a897e6977e4881d199626677a44 else 0)))) else (if j < 421 then (if j < 401 then (if j < 400 then (if j = 399 then 0x800015ade286a8b7d6197f913946727be40 else 0) else (if j = 400 then 0x800014fde0822c87ea197ed019628b7b63a else 0)) else (if j < 402 then (if j = 401 then 0x800015a9e874ab28b9ff7e50b92a827ee3b else 0) else (if j = 402 then 0x80001471bd8fe9f7f24d81cfe986707aa41 else 0))) else (if j < 441 then (if j < 440 then (if j = 421 then 0x803ba6f32b8240147bf86bf6835e045be94 else 0) else (if j = 440 then 0x803ff531ce5e9dc86b775ad8a9f15583f2c else 0)) else (if j < 442 then (if j = 441 then 0x800016367c911b7e28736e635945a6a4995 else 0) else (if j = 442 then 0x800015d6849b174dbcbb66e45999b6a4d7c else 0)))))) else (if j < 534 then (if j < 484 then (if j < 480 then (if j < 478 then (if j = 477 then 0x800016757b8de588125684123922667524a else 0) else (if j < 479 then (if j = 478 then 0x80001579918ea90792658450c94a7475249 else 0) else (if j = 479 then 0x80001551918d66e8a6518250d966657a643 else 0))) else (if j < 482 then (if j < 481 then (if j = 480 then 0x800015319a852b28b62b7f906966827aa39 else 0) else (if j = 481 then 0x8000158947a025c762a58891595a5d6fa54 else 0)) else (if j < 483 then (if j = 482 then 0x800015d1179128584e9d87d10942707024e else 0) else (if j = 483 then 0x80001521a37b2ab8a658848ff9367a79645 else 0)))) else (if j < 519 then (if j < 486 then (if j < 485 then (if j = 484 then 0x800015e5598466f8f2788651192a687624a else 0) else (if j = 485 then 0x800014454f942a08669b864f898e6f74e47 else 0)) else (if j < 514 then (if j = 486 then 0x800015c92a99a3b846b78b11c93e526ee58 else 0) else (if j = 514 then 0x803ff8fe3d51aef651ba794a9a69abc6e19 else 0))) else (if j < 532 then (if j < 531 then (if j = 519 then 0x803ffa361f46f0953ddf784b2a81b5c91fa else 0) else (if j = 531 then 0x800017529d5fa5d9dd3f9752f5de9e9edeb else 0)) else (if j < 533 then (if j = 532 then 0x800017b2436227096980961326168f9d1f4 else 0) else (if j = 533 then 0x80001752555c651a01979113662e7fa15fb else 0))))) else (if j < 556 then (if j < 545 then (if j < 543 then (if j = 534 then 0x800017f265562379f993945246467ea11fc else 0) else (if j < 544 then (if j = 543 then 0x800018720052a659cdc29292865a77a0e02 else 0) else (if j = 544 then 0x800017fe1c5ee829b57b959415e28b9e5f1 else 0))) else (if j < 547 then (if j < 546 then (if j = 545 then 0x80001851cc61678921db9213c6626f9c606 else 0) else (if j = 546 then 0x8000183a545fa709a5489a9285e2949f1eb else 0)) else (if j < 552 then (if j = 547 then 0x8000187a1a61a57909aa9712e64e7a9c1fc else 0) else (if j = 552 then 0x80001949d852a45969ec93925696629fe09 else 0)))) else (if j < 639 then (if j < 598 then (if j < 560 then (if j = 556 then 0x8000173e015165fa12076dd6b80210a4a40 else 0) else (if j = 560 then 0x800016e64855e42a05e46dd7e839fda3a37 else 0)) else (if j < 638 then (if j = 598 then 0x803ff8ea1a3ab0b771d9818b5a619fc69fb else 0) else (if j = 638 then 0x80001632a24b7359211e49a4cad1939cdce else 0))) else (if j < 746 then (if j < 658 then (if j = 639 then 0x8000159a9b42b559713949e4aae18d9edca else 0) else (if j = 658 then 0x803ff5810d60e1f8f3ad661389d5529a306 else 0)) else (if j < 749 then (if j = 746 then 0x8003fce001d51874d6b949249b997083a41 else 0) else (if j = 749 then 0x8007aec001b01aa4a6b952a3daed878323c else 0)))))))

private theorem pass000 :
    segment (fun k => checkPair 211 oHint uHint (211+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 211 oHint uHint (211+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 211 oHint uHint (211+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 211 oHint uHint (211+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 211 oHint uHint (211+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 211 oHint uHint (211+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 211 oHint uHint (211+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 211 oHint uHint (211+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 211 oHint uHint (211+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 211 oHint uHint (211+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 211 oHint uHint (211+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 211 oHint uHint (211+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 211 oHint uHint (211+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 211 oHint uHint (211+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 211 oHint uHint (211+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 211 oHint uHint (211+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 211 oHint uHint (211+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 211 oHint uHint (211+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 211 oHint uHint (211+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 211 oHint uHint (211+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 211 oHint uHint (211+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 211 oHint uHint (211+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 211 oHint uHint (211+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 211 oHint uHint (211+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 211 oHint uHint (211+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 211 oHint uHint (211+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 211 oHint uHint (211+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 211 oHint uHint (211+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 211 oHint uHint (211+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 211 oHint uHint (211+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 211 oHint uHint (211+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 211 oHint uHint (211+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 211 oHint uHint (211+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 211 oHint uHint (211+k)) 528 16 := by
  decide +kernel


private theorem pass544 :
    segment (fun k => checkPair 211 oHint uHint (211+k)) 544 16 := by
  decide +kernel


private theorem pass560 :
    segment (fun k => checkPair 211 oHint uHint (211+k)) 560 12 := by
  decide +kernel


theorem checked : Rows 211 212 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 pass048)) (append_segment (append_segment pass064 pass080) (append_segment pass096 (append_segment pass112 pass128)))) (append_segment (append_segment (append_segment pass144 pass160) (append_segment pass176 pass192)) (append_segment (append_segment pass208 pass224) (append_segment pass240 (append_segment pass256 pass272))))) (append_segment (append_segment (append_segment (append_segment pass288 pass304) (append_segment pass320 pass336)) (append_segment (append_segment pass352 pass368) (append_segment pass384 (append_segment pass400 pass416)))) (append_segment (append_segment (append_segment pass432 pass448) (append_segment pass464 pass480)) (append_segment (append_segment pass496 pass512) (append_segment pass528 (append_segment pass544 pass560))))))

end Row211

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
