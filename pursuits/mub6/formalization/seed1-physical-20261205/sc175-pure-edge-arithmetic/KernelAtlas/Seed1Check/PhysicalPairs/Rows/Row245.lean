import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row245

private def oHint (j : Nat) : Nat := (if j < 691 then (if j < 603 then (if j < 530 then (if j < 526 then (if j < 525 then (if j = 349 then 0xa4e54ad95a8000784fdeffc7a52a094baf8 else 0) else (if j = 525 then 0x4a306ffd008dc8044335826017b0b77837a else 0)) else (if j < 527 then (if j = 526 then 0x4baeeffcf68ece634313885f77ccb37f34e else 0) else (if j < 528 then (if j = 527 then 0x4a2f5ffc97904da48f2486e107dca376769 else 0) else (if j = 528 then 0x4c2faffcea8b4d53d71b901d2804aa76771 else 0)))) else (if j < 600 then (if j < 599 then (if j = 530 then 0x452cfffcb08c9063fb1480e0e7d49c7e36c else 0) else (if j = 599 then 0x4df01ffcf89149944b148c1cc8a8bb74356 else 0)) else (if j < 601 then (if j = 600 then 0x47ad1ffccd920d33f31579e1c7f8bb82344 else 0) else (if j < 602 then (if j = 601 then 0x49eebffcdc908f03baff8e5d28949e79f53 else 0) else (if j = 602 then 0x4aee5ffd1c8dca23eb0e861bf89cc77a35a else 0))))) else (if j < 633 then (if j < 605 then (if j < 604 then (if j = 603 then 0x46adbffce88d4d143b00879cc8bca478369 else 0) else (if j = 604 then 0x4b6e8ffd229249c3eef9885b193cc57ab38 else 0)) else (if j < 606 then (if j = 605 then 0x456c1ffcda8f11e336f882df484c9d8374c else 0) else (if j < 607 then (if j = 606 then 0x472c4ffcd8934f33baf27edf28c8b082331 else 0) else (if j = 607 then 0x42adeffd0792cea352eb879af9608f7e75c else 0)))) else (if j < 688 then (if j < 634 then (if j = 633 then 0x77cadffca960dc4b9933d49324d5b2cfd58 else 0) else (if j < 635 then (if j = 634 then 0x7c886ffcb85f1a2c3d25ed0d64edb2cd954 else 0) else (if j = 635 then 0x82ca8ffc845e1ccbf144e6d25495bbc494e else 0))) else (if j < 689 then (if j = 688 then 0x87c9fffc93631c1c0526fa4fd3d1bcbf96b else 0) else (if j < 690 then (if j = 689 then 0x7fca9ffcb55fdc4bb125e5914439bfca161 else 0) else (if j = 690 then 0x820c2ffcbd5c5d5b113ed49613fdd1c8559 else 0)))))) else (if j < 702 then (if j < 696 then (if j < 693 then (if j < 692 then (if j = 691 then 0x868abffcc85b9beb6d38e052c451e0c6945 else 0) else (if j = 692 then 0x8acc7ffccc53dddb1d47df55039de5c5d4d else 0)) else (if j < 694 then (if j = 693 then 0x8a0caffc935b1e6b6549e69433e5d2be95b else 0) else (if j < 695 then (if j = 694 then 0x8e4c8ffc89601deb6944f0941379d1b756d else 0) else (if j = 695 then 0x8f0c9ffcb357de7b3d3deed4b2f1d7bc96f else 0)))) else (if j < 699 then (if j < 697 then (if j = 696 then 0x8d8bfffcb35a5d0b5146e69493c5e3bd951 else 0) else (if j < 698 then (if j = 697 then 0x8d8baffcba4d5e0bb14be6534431e9c312f else 0) else (if j = 698 then 0x920daffc7f581ebb7160ec540421e5b4d4b else 0))) else (if j < 700 then (if j = 699 then 0x924f0ffc9653df3af570dc97b405f0b4d4a else 0) else (if j < 701 then (if j = 700 then 0x948edffc8b575fbb0560ed555375e5b1d68 else 0) else (if j = 701 then 0x94d00ffc6d5d9fbad170e457b3d1e9aa169 else 0))))) else (if j < 730 then (if j < 704 then (if j < 703 then (if j = 702 then 0x970dbffcc0519dfb1958edd56341f2b5956 else 0) else (if j = 703 then 0x940edffcb74bdf7af569e317b341e8b7d5d else 0)) else (if j < 705 then (if j = 704 then 0x988e7ffcae52df7b114ff7d4d2cde3b0177 else 0) else (if j < 706 then (if j = 705 then 0x9a107ffcaf48e01ac57fe51733a5fbaed52 else 0) else (if j = 706 then 0x9b526ffc9752212a3d82e49823b1faa3173 else 0)))) else (if j < 747 then (if j < 745 then (if j = 730 then 0xbcd7ee3e8400727066bbb757f5728f18b42 else 0) else (if j < 746 then (if j = 745 then 0x9c10affcc942607ad975eb973335f0ac967 else 0) else (if j = 746 then 0xa0cf9ffcf137e0db654efe55c261e2ac574 else 0))) else (if j < 748 then (if j = 747 then 0x9e13fffce036e21a4595dd98c41e00a1569 else 0) else (if j < 749 then (if j = 748 then 0xa1d17ffd0732228ae553fd148305e8a457f else 0) else (if j = 749 then 0xa411df315823a22b7d51ffd47319dda2582 else 0)))))))

private def uHint (j : Nat) : Nat := (if j < 448 then (if j < 287 then (if j < 282 then (if j < 274 then (if j < 271 then (if j = 270 then 0x8004dffde74562c45dc4e7e5327dcf45688 else 0) else (if j = 271 then 0x80001e35eb406344d21eec64f219ca3faaf else 0)) else (if j < 278 then (if j = 274 then 0x800019999f78a782fade66643932186662c else 0) else (if j < 279 then (if j = 278 then 0x800019658b6fad3322c064e4d91e246362e else 0) else (if j = 279 then 0x8000197d9581f202ca35622349921b67e2b else 0)))) else (if j < 284 then (if j < 283 then (if j = 282 then 0x800019e1807870f196b26423e93e2962a37 else 0) else (if j = 283 then 0x800019c1bd70ae830a6664a5b8ce2c66a20 else 0)) else (if j < 285 then (if j = 284 then 0x80001979878738d2d1c45f22c9c22567e2a else 0) else (if j < 286 then (if j = 285 then 0x800019f97e8ab9f18ddf5f62999a376662c else 0) else (if j = 286 then 0x80001e662a58602439ccf0a601c9b642aa6 else 0))))) else (if j < 389 then (if j < 289 then (if j < 288 then (if j = 287 then 0x80001e59fb4821c4ba06ee6601c5c4406ac else 0) else (if j = 288 then 0x80001de2344b206511dfe9a6123dbd4329e else 0)) else (if j < 291 then (if j = 289 then 0x80001e6a3e4ede54fdcbf0e6e1b5b440aa6 else 0) else (if j < 347 then (if j = 291 then 0x80001a1d717b3313461b6862098e2364a2e else 0) else (if j = 347 then 0x8000189977881eaa39c4ab15e33a8080aa2 else 0)))) else (if j < 398 then (if j < 397 then (if j = 389 then 0x8039c885335c98bffdb164b093099cdcd92 else 0) else (if j = 397 then 0x803bb7f1763d647ffd5655b2d36996e1184 else 0)) else (if j < 444 then (if j = 398 then 0x8000182d33ced2d86e35df0a68893c84a67 else 0) else (if j < 446 then (if j = 444 then 0x800014ea64c395c79e1978982d35326e264 else 0) else (if j = 446 then 0x800014f22bb896885643761a0c59397326b else 0)))))) else (if j < 482 then (if j < 463 then (if j < 457 then (if j < 456 then (if j = 448 then 0x8000140645d113188e2d75589d45286fe68 else 0) else (if j = 456 then 0x8000153e51bed2e8223876999c993e6fe69 else 0)) else (if j < 460 then (if j = 457 then 0x8000144a70c615274e4979588d192b6c670 else 0) else (if j < 462 then (if j = 460 then 0x803743a61b6859172bff9351a7e5516b3a2 else 0) else (if j = 462 then 0x803674fa2c599ad617ff8e511859596c397 else 0)))) else (if j < 477 then (if j < 465 then (if j = 463 then 0x803684aa1664d8e683ff91507829616d395 else 0) else (if j = 465 then 0x80382492166458f69fff8b5327f5506b3a9 else 0)) else (if j < 479 then (if j = 477 then 0x8000188520bed4691234d60c48793c88a62 else 0) else (if j < 481 then (if j = 479 then 0x800017dd22c05359724ed74a38c1368a66d else 0) else (if j = 481 then 0x800017c903cf53c8b65ddb4998e92987275 else 0))))) else (if j < 496 then (if j < 485 then (if j < 484 then (if j = 482 then 0x80001824d9b997b9765ccf4c78c52a8ae72 else 0) else (if j = 484 then 0x800018190aaf55f9d65ccc0c58bd368da6d else 0)) else (if j < 486 then (if j = 485 then 0x8000175cf4be96e96a6fd1ca99012a89e7b else 0) else (if j < 487 then (if j = 486 then 0x800017b8f5c852598a70d708b925258be77 else 0) else (if j = 487 then 0x800014ee13c016586e369ba745995e6e29a else 0)))) else (if j < 506 then (if j < 499 then (if j = 496 then 0x8000141e11b916c8ae6f92e7a5e94b716a8 else 0) else (if j < 505 then (if j = 499 then 0x8000147dd1ae1809867989e826194d776a0 else 0) else (if j = 505 then 0x8000140642b41977fe5f78dafc013072e72 else 0))) else (if j < 509 then (if j = 506 then 0x800014ba69a71b06ee657b9b4ba13e71273 else 0) else (if j < 710 then (if j = 509 then 0x803954d5fa5d17f77fff8a14f7814966fc4 else 0) else (if j = 710 then 0x80384a7e536ca352f269ffc4aa959a4a64c else 0)))))))

private theorem pass000 :
    segment (fun k => checkPair 245 oHint uHint (245+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 245 oHint uHint (245+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 245 oHint uHint (245+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 245 oHint uHint (245+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 245 oHint uHint (245+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 245 oHint uHint (245+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 245 oHint uHint (245+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 245 oHint uHint (245+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 245 oHint uHint (245+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 245 oHint uHint (245+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 245 oHint uHint (245+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 245 oHint uHint (245+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 245 oHint uHint (245+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 245 oHint uHint (245+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 245 oHint uHint (245+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 245 oHint uHint (245+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 245 oHint uHint (245+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 245 oHint uHint (245+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 245 oHint uHint (245+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 245 oHint uHint (245+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 245 oHint uHint (245+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 245 oHint uHint (245+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 245 oHint uHint (245+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 245 oHint uHint (245+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 245 oHint uHint (245+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 245 oHint uHint (245+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 245 oHint uHint (245+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 245 oHint uHint (245+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 245 oHint uHint (245+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 245 oHint uHint (245+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 245 oHint uHint (245+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 245 oHint uHint (245+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 245 oHint uHint (245+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 245 oHint uHint (245+k)) 528 10 := by
  decide +kernel


theorem checked : Rows 245 246 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 pass048)) (append_segment (append_segment pass064 pass080) (append_segment pass096 pass112))) (append_segment (append_segment (append_segment pass128 pass144) (append_segment pass160 pass176)) (append_segment (append_segment pass192 pass208) (append_segment pass224 (append_segment pass240 pass256))))) (append_segment (append_segment (append_segment (append_segment pass272 pass288) (append_segment pass304 pass320)) (append_segment (append_segment pass336 pass352) (append_segment pass368 pass384))) (append_segment (append_segment (append_segment pass400 pass416) (append_segment pass432 pass448)) (append_segment (append_segment pass464 pass480) (append_segment pass496 (append_segment pass512 pass528))))))

end Row245

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
