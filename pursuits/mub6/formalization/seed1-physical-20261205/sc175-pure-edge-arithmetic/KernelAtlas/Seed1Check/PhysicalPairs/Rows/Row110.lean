import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row110

private def oHint (j : Nat) : Nat := (if j < 425 then (if j < 236 then (if j < 232 then (if j < 230 then (if j = 229 then 0x29e2d3ca73883ff35da8329ccd2a032b362 else 0) else (if j < 231 then (if j = 230 then 0x25e5a2b68989bff3a1c0361e8c15ee23faf else 0) else (if j = 231 then 0x296392ea888dfff39da333debc85f925387 else 0))) else (if j < 234 then (if j < 233 then (if j = 232 then 0x24e352e6bb8bbff31d9b2b9c7cb21329f93 else 0) else (if j = 233 then 0x25a422da708b3ff391ce38dbacadf229b92 else 0)) else (if j < 235 then (if j = 234 then 0x2be172823f987ff3f1c63f1c5d25ee26763 else 0) else (if j = 235 then 0x25a2f2b28b927ff365ab34199d260e2cf7f else 0)))) else (if j < 241 then (if j < 239 then (if j < 237 then (if j = 236 then 0x2aa171ae369efff435d9455a0d25eb2836b else 0) else (if j = 237 then 0x2cdff2de4d9bbff3a9a73a598de20c2cf3b else 0)) else (if j < 240 then (if j = 239 then 0x25e5115e71913ff411f3411d9badd6233c9 else 0) else (if j = 240 then 0x23e61126a2927ff3e5d53a1ebb71e220bdf else 0))) else (if j < 423 then (if j < 265 then (if j = 241 then 0x1fa5512a6675b9a466c7361f3b95ba243ff else 0) else (if j = 265 then 0x23e4e00682953d449e2e371d8bd9dc27bd2 else 0)) else (if j < 424 then (if j = 423 then 0x47a5385ac50060ca768975b1393489592cb else 0) else (if j = 424 then 0x4a648886b80060fab2767a6f191c915e6c5 else 0))))) else (if j < 433 then (if j < 429 then (if j < 427 then (if j < 426 then (if j = 425 then 0x49e5784aac00614a7e9e74b1f9249859ab7 else 0) else (if j = 426 then 0x406318f279005e0b829878f0890c685e2e2 else 0)) else (if j < 428 then (if j = 427 then 0x3d2338fe6f005d0bce9d79f1890c515b2f1 else 0) else (if j = 428 then 0x4061697678005cdbc67881ada9145a626e8 else 0))) else (if j < 431 then (if j < 430 then (if j = 429 then 0x466398ca7b005fbb369878702900885f2c9 else 0) else (if j = 430 then 0x42a388fa6b005ebb8e9779f109006c5dad7 else 0)) else (if j < 432 then (if j = 431 then 0x3b20d9ae3d005bcc9e8283ae78cc3665efb else 0) else (if j = 432 then 0x392119861f005bbc66bd7a71a8c844622f0 else 0)))) else (if j < 437 then (if j < 435 then (if j < 434 then (if j = 433 then 0x41de5a4224005bfc4a86872c38c45a6e2d1 else 0) else (if j = 434 then 0x3c1eba2e07005a9caaa884aee8c040676e5 else 0)) else (if j < 436 then (if j = 435 then 0x38ddda89cf005a7d36a986eef874286d6ee else 0) else (if j = 436 then 0x321dea5a070096fd92998b6d98bc016871a else 0))) else (if j < 439 then (if j < 438 then (if j = 437 then 0x2f5e0a35ee05165d9ab4856ee894016b31e else 0) else (if j = 438 then 0x321b4ab99112948e12b88e6d98240171b13 else 0)) else (if j < 440 then (if j = 439 then 0x3759eb3db506d67dfe8696aa884c01796f9 else 0) else (if j = 440 then 0x3ad6a95ddb35154c96889da6e7f4018fed8 else 0))))))

private def uHint (j : Nat) : Nat := (if j < 418 then (if j < 162 then (if j < 124 then (if j < 118 then (if j < 114 then (if j < 113 then (if j = 112 then 0x8000184d427d971a82a1c29928b9387ddfe else 0) else (if j = 113 then 0x8000181d3874540b56d7c598c87d2b81e04 else 0)) else (if j < 116 then (if j = 114 then 0x800017dd59749bbb2257bfd808bd49839f5 else 0) else (if j < 117 then (if j = 116 then 0x800018e17b7f944962b1c45b28953c765fb else 0) else (if j = 117 then 0x800018215b8090eabadbc6995889337c201 else 0)))) else (if j < 121 then (if j < 119 then (if j = 118 then 0x800018ad6d73913a6ee8c79ac8592f79e00 else 0) else (if j = 119 then 0x80001815977cd59a1e8dc15a587d4c7c1f3 else 0)) else (if j < 122 then (if j = 121 then 0x8000184cf87319dc5275c55698dd36851fa else 0) else (if j < 123 then (if j = 122 then 0x800018b12a61d83bf6a0c658688534829fb else 0) else (if j = 123 then 0x800018dcfc72145bbececa9828a9287d602 else 0))))) else (if j < 137 then (if j < 127 then (if j < 126 then (if j = 124 then 0x800017e55f72588bbe64c49798954b839ef else 0) else (if j = 126 then 0x800018ad45679bdb6a58c45848b148801f1 else 0)) else (if j < 130 then (if j = 127 then 0x80001839966b18bade6cc1d9986950801ef else 0) else (if j < 133 then (if j = 130 then 0x80399730f17fa2a467ff744de5b6538c359 else 0) else (if j = 133 then 0x800018914b5fa785cf298b2cb75232471d5 else 0)))) else (if j < 157 then (if j < 156 then (if j = 137 then 0x800017e53d72e8962eeb88ab776e38485e3 else 0) else (if j = 156 then 0x8033493510695ec44bff6f92b682348a311 else 0)) else (if j < 158 then (if j = 157 then 0x803438f11568e0242bff7091a6763a8b318 else 0) else (if j < 161 then (if j = 158 then 0x803717f0d27ce26463ff71d0c5d6438b73e else 0) else (if j = 161 then 0x8034f8551072a1f3cbff6c91e61e3f8bf31 else 0)))))) else (if j < 331 then (if j < 228 then (if j < 172 then (if j < 163 then (if j = 162 then 0x8036484d187421b3abff701056263e8bb3d else 0) else (if j = 163 then 0x8035b850df7622743bff70526622318b329 else 0)) else (if j < 215 then (if j = 172 then 0x80362ec26544687006474da35a1a3f65e40 else 0) else (if j < 220 then (if j = 215 then 0x803ffa0a58a58484ab14b2ddf904b94334d else 0) else (if j = 220 then 0x803ffafe66a908930adfb45d58e4b247b4c else 0)))) else (if j < 314 then (if j < 313 then (if j = 228 then 0x803ff95e57934cf36753aedf391ca44674c else 0) else (if j = 313 then 0x8000167e5f8ecbfdc99ba35c482d7a6768f else 0)) else (if j < 322 then (if j = 314 then 0x800017426b8489ac5207a51cf8515969a8b else 0) else (if j < 327 then (if j = 322 then 0x800016ee28858fea1e83a59e88614c6e269 else 0) else (if j = 327 then 0x8000166a208c4c7b6278a95e583d4770265 else 0))))) else (if j < 342 then (if j < 339 then (if j < 338 then (if j = 331 then 0x800017b2488309fac671ac5e28553b6f664 else 0) else (if j = 338 then 0x80001916146a26d5f21d7062746a9d7e66c else 0)) else (if j < 340 then (if j = 339 then 0x80001a362460a624e23a702273f6b77c679 else 0) else (if j < 341 then (if j = 340 then 0x80001a12415fa4d556216ba33422b17da73 else 0) else (if j = 341 then 0x8000188a086128b616497161e476a07da70 else 0)))) else (if j < 345 then (if j < 343 then (if j = 342 then 0x8000192a2651a6b652516b622476aa7ee74 else 0) else (if j < 344 then (if j = 343 then 0x800018b63a5be536464b6be2c482947ea7a else 0) else (if j = 344 then 0x800019ca085f644662336e21c47aa280271 else 0))) else (if j < 346 then (if j = 345 then 0x800018923963a456ea1a6b22b4c68b8166a else 0) else (if j < 416 then (if j = 346 then 0x800019ba2552a2e662636ae1f4729c80682 else 0) else (if j = 416 then 0x800016925e794b0a56d6a79fb8212074674 else 0))))))) else (if j < 656 then (if j < 578 then (if j < 515 then (if j < 511 then (if j < 421 then (if j = 418 then 0x8000161e817cc0bd62a4a55f77dd297368a else 0) else (if j = 421 then 0x8000186a2e7ec8895edfa86008810d76660 else 0)) else (if j < 513 then (if j = 511 then 0x8036fe25cc641494ca9effd7e66d987f159 else 0) else (if j < 514 then (if j = 513 then 0x80381e55b4648b053b26ffd7e651a181d51 else 0) else (if j = 514 then 0x80390e55c86946648775ffd78645a98414d else 0)))) else (if j < 517 then (if j < 516 then (if j = 515 then 0x80384e75cb5a53c37b13ffd726c59a7f153 else 0) else (if j = 516 then 0x8036ee71b8545a146aa1ffd756e1907d556 else 0)) else (if j < 518 then (if j = 517 then 0x8037be31ad5ad99446b1ffd7e6c98d7bd5b else 0) else (if j < 519 then (if j = 518 then 0x8036be39d25f9d03966effd766c58f7c55e else 0) else (if j = 519 then 0x8039de79d85b8df36f60ffd6d6bda18094e else 0))))) else (if j < 591 then (if j < 586 then (if j < 585 then (if j = 578 then 0x803dadb99571b3d3c10fffe00535407ad84 else 0) else (if j = 585 then 0x80380d819378012912d4ffd8d5a1a986950 else 0)) else (if j < 589 then (if j = 586 then 0x80374db9b16592d73650ffd8e64d917e15b else 0) else (if j < 590 then (if j = 589 then 0x80369d25957cc0180b27f499b5b5b58795f else 0) else (if j = 590 then 0x8037fde17f6ace9646e2ffd93629947fd59 else 0)))) else (if j < 596 then (if j < 594 then (if j = 591 then 0x8036ce05b15d9c555a3cffd886b9867a95f else 0) else (if j < 595 then (if j = 594 then 0x80376e358c640f0606e5ffd836559982550 else 0) else (if j = 595 then 0x8038cde5756d88266b3cffd8d60d9e82d54 else 0))) else (if j < 597 then (if j = 596 then 0x8037de1db2695014530affd826519b80d56 else 0) else (if j < 598 then (if j = 597 then 0x80370e619f60d5e436daffd7969d9380d53 else 0) else (if j = 598 then 0x8038ee799c5f0c24bb58ffd6e68da28394d else 0)))))) else (if j < 680 then (if j < 665 then (if j < 661 then (if j < 657 then (if j = 656 then 0x803a3cbdc76de497bd1effdd75016e80175 else 0) else (if j = 657 then 0x803b9c81ba7a217a389bffdcb4d57082d7d else 0)) else (if j < 663 then (if j = 661 then 0x80001861ec52228b09cbac671595e98317f else 0) else (if j < 664 then (if j = 663 then 0x8000180dda5a5abb9a29aaa8654dcd82d9c else 0) else (if j = 664 then 0x80001955f84ba1cbad7fb626f5b1d88096e else 0)))) else (if j < 668 then (if j < 667 then (if j = 665 then 0x8000198e0158e2fbe510be2565b5d480969 else 0) else (if j = 667 then 0x800019763948a38b6d35b82755b5db8055c else 0)) else (if j < 669 then (if j = 668 then 0x800018be315163bb9d39b3a7057de586163 else 0) else (if j < 678 then (if j = 669 then 0x80001801d8621e7a9a16a8e7a589dd8099b else 0) else (if j = 678 then 0x800017f6948498b9557e9b120b41778ba08 else 0))))) else (if j < 752 then (if j < 713 then (if j < 684 then (if j = 680 then 0x800018c5fc9d54c919cf9610bb51808ca1a else 0) else (if j = 684 then 0x80001ab9749618c8a5d794d10af9819021c else 0)) else (if j < 716 then (if j = 713 then 0x80001a653fb896b7d5eb96905b757a8b21b else 0) else (if j < 744 then (if j = 716 then 0x8000192978b8551929c696108b81728e614 else 0) else (if j = 744 then 0x803ff7223b4127eb39af91d71c663736e1b else 0)))) else (if j < 763 then (if j < 753 then (if j = 752 then 0x803ff5ce403924cde1a89bd66bfe293163d else 0) else (if j < 760 then (if j = 753 then 0x803ff6ae3e3d236e555ba156bbda0f2fa4d else 0) else (if j = 760 then 0x803ff606691fe2ef8d899f56ac12112da4e else 0))) else (if j < 765 then (if j = 763 then 0x80001a9a7937e6293d5288662432689a9a2 else 0) else (if j < 768 then (if j = 765 then 0x80035d3ac900671881577fa9241e6a9a19a else 0) else (if j = 768 then 0x80001882375f6649c15b8e2374825c9adac else 0))))))))

private theorem pass000 :
    segment (fun k => checkPair 110 oHint uHint (110+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 110 oHint uHint (110+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 110 oHint uHint (110+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 110 oHint uHint (110+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 110 oHint uHint (110+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 110 oHint uHint (110+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 110 oHint uHint (110+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 110 oHint uHint (110+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 110 oHint uHint (110+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 110 oHint uHint (110+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 110 oHint uHint (110+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 110 oHint uHint (110+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 110 oHint uHint (110+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 110 oHint uHint (110+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 110 oHint uHint (110+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 110 oHint uHint (110+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 110 oHint uHint (110+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 110 oHint uHint (110+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 110 oHint uHint (110+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 110 oHint uHint (110+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 110 oHint uHint (110+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 110 oHint uHint (110+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 110 oHint uHint (110+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 110 oHint uHint (110+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 110 oHint uHint (110+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 110 oHint uHint (110+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 110 oHint uHint (110+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 110 oHint uHint (110+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 110 oHint uHint (110+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 110 oHint uHint (110+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 110 oHint uHint (110+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 110 oHint uHint (110+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 110 oHint uHint (110+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 110 oHint uHint (110+k)) 528 16 := by
  decide +kernel


private theorem pass544 :
    segment (fun k => checkPair 110 oHint uHint (110+k)) 544 16 := by
  decide +kernel


private theorem pass560 :
    segment (fun k => checkPair 110 oHint uHint (110+k)) 560 16 := by
  decide +kernel


private theorem pass576 :
    segment (fun k => checkPair 110 oHint uHint (110+k)) 576 16 := by
  decide +kernel


private theorem pass592 :
    segment (fun k => checkPair 110 oHint uHint (110+k)) 592 16 := by
  decide +kernel


private theorem pass608 :
    segment (fun k => checkPair 110 oHint uHint (110+k)) 608 16 := by
  decide +kernel


private theorem pass624 :
    segment (fun k => checkPair 110 oHint uHint (110+k)) 624 16 := by
  decide +kernel


private theorem pass640 :
    segment (fun k => checkPair 110 oHint uHint (110+k)) 640 16 := by
  decide +kernel


private theorem pass656 :
    segment (fun k => checkPair 110 oHint uHint (110+k)) 656 16 := by
  decide +kernel


private theorem pass672 :
    segment (fun k => checkPair 110 oHint uHint (110+k)) 672 1 := by
  decide +kernel


theorem checked : Rows 110 111 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 (append_segment pass048 pass064))) (append_segment (append_segment pass080 pass096) (append_segment pass112 (append_segment pass128 pass144)))) (append_segment (append_segment (append_segment pass160 pass176) (append_segment pass192 (append_segment pass208 pass224))) (append_segment (append_segment pass240 (append_segment pass256 pass272)) (append_segment pass288 (append_segment pass304 pass320))))) (append_segment (append_segment (append_segment (append_segment pass336 pass352) (append_segment pass368 (append_segment pass384 pass400))) (append_segment (append_segment pass416 (append_segment pass432 pass448)) (append_segment pass464 (append_segment pass480 pass496)))) (append_segment (append_segment (append_segment pass512 pass528) (append_segment pass544 (append_segment pass560 pass576))) (append_segment (append_segment pass592 (append_segment pass608 pass624)) (append_segment pass640 (append_segment pass656 pass672))))))

end Row110

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
