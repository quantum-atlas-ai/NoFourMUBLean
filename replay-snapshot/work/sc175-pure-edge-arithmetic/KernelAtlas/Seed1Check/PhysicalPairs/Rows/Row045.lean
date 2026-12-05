import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row045

private def oHint (j : Nat) : Nat := (if j < 474 then (if j < 467 then (if j < 387 then (if j < 385 then (if j = 384 then 0x9ec7489782006302838036f877d83068bb9 else 0) else (if j < 386 then (if j = 385 then 0xa2c6d8db9d006182377e34fa67ac545b7be else 0) else (if j = 386 then 0xa588c83f83005fb3f76c3ff9e7a8455c3a8 else 0))) else (if j < 388 then (if j = 387 then 0xac4688cb95005d538f75393e77583951bc1 else 0) else (if j < 466 then (if j = 388 then 0xa405b7cfbf005fb36372333a27ec3a567e7 else 0) else (if j = 466 then 0xae07a8af890061e1dfab3bfba728275dfd2 else 0)))) else (if j < 470 then (if j < 468 then (if j = 467 then 0xad46b81fbf0061e1ff9437ba276437553ff else 0) else (if j < 469 then (if j = 468 then 0xb085985fa706e031f39e353cc7282455bff else 0) else (if j = 469 then 0xb5c5e897c401de420b9f363ee6f84446fff else 0))) else (if j < 472 then (if j < 471 then (if j = 470 then 0xb049a8139e005f93538743fab7345450fc7 else 0) else (if j = 471 then 0xb849587385005d03c79045bf06d0324dbc1 else 0)) else (if j < 473 then (if j = 472 then 0xaec5a7b7de08dc835f6933fcb77c6840fff else 0) else (if j = 473 then 0xaf869787b100601303a33a7b675c0e593fc else 0))))) else (if j < 611 then (if j < 507 then (if j < 475 then (if j = 474 then 0xba47382ba4091b93cb783dfff6e03a443ea else 0) else (if j < 476 then (if j = 475 then 0xbbc86777a9005dd39fa9433e66d4184c7f6 else 0) else (if j = 476 then 0xba88d7c3a60e1f026b9e413c06c0434c3ff else 0))) else (if j < 609 then (if j < 608 then (if j = 507 then 0xd85a4ad96cffc2f25b27dbd8df701403ef8 else 0) else (if j = 608 then 0x6a2d55f4ec8b7ff8296e6d637d2e5332d96 else 0)) else (if j < 610 then (if j = 609 then 0x6a6d1628c68c3ff8a1676c64ace64f31da0 else 0) else (if j = 610 then 0x652dc668fc94bff7bd366e21bdae643357d else 0)))) else (if j < 614 then (if j < 612 then (if j = 611 then 0x692db624f68d7ff845486ee34d4e5630591 else 0) else (if j < 613 then (if j = 612 then 0x6a2d56250d88fff7cd616ea33d7e4133594 else 0) else (if j = 613 then 0x636db6b919983ff72d196ba1be264c3517c else 0))) else (if j < 616 then (if j < 615 then (if j = 614 then 0x65ae069d18983ff78d0a6ca2cde24a31586 else 0) else (if j = 615 then 0x62ee96a501a13ff7a8f46a22ade6662ed7e else 0)) else (if j < 617 then (if j = 616 then 0x67edc654f1943ff8113468a44d664d3099d else 0) else (if j = 617 then 0x642d7690cc94bff8014b6ae30d566733986 else 0))))))

private def uHint (j : Nat) : Nat := (if j < 513 then (if j < 286 then (if j < 166 then (if j < 104 then (if j < 102 then (if j < 101 then (if j = 99 then 0x80001895fca6dd44ba417b6568a9f172dd5 else 0) else (if j = 101 then 0x80001862219a9af52e607be6285ddc761df else 0)) else (if j < 103 then (if j = 102 then 0x80001879dc995935ea9279257845cc78a02 else 0) else (if j = 103 then 0x80001955f29e9a456e417ee5c865da72de8 else 0))) else (if j < 140 then (if j < 136 then (if j = 104 then 0x8000192221a4238495ab83636981f76e1ae else 0) else (if j = 136 then 0x800019611e4ba7f8f6a09ad8c3fe6c91258 else 0)) else (if j < 144 then (if j = 140 then 0x80001952af77d60a45289428f56226821a2 else 0) else (if j < 146 then (if j = 144 then 0x800019a669771489bd9b9567061e138658d else 0) else (if j = 146 then 0x800019666b8455b93d8093e716460d85192 else 0))))) else (if j < 191 then (if j < 186 then (if j < 172 then (if j = 166 then 0x803ffff5234ae43426684262baae05ac969 else 0) else (if j = 172 then 0x80001dca230feb23d2799e5b35e5f180a78 else 0)) else (if j < 187 then (if j = 186 then 0x800019ddb35be3a7ba3b93dc754a2882a70 else 0) else (if j < 189 then (if j = 187 then 0x80001a615a63a178664b93dcd5161b85676 else 0) else (if j = 189 then 0x80001a45144de748e6769d9873fe5f93a56 else 0)))) else (if j < 241 then (if j < 238 then (if j = 191 then 0x80001920fc612c08b64999d9040a5e98a48 else 0) else (if j = 238 then 0x803ffa0f047b1e21465a6b8ec8d5b7dae09 else 0)) else (if j < 250 then (if j = 241 then 0x803ff866c463a2e35a8e674f9909cbd3e0a else 0) else (if j < 265 then (if j = 250 then 0x803ffeb91b54a8e4ee1b3fa14ade14a6589 else 0) else (if j = 265 then 0x803ff5eb16856883420269cec979b4d1e08 else 0)))))) else (if j < 359 then (if j < 352 then (if j < 348 then (if j < 289 then (if j = 286 then 0x80001892786921c5365884eac3d205652b2 else 0) else (if j = 289 then 0x800018da6b649de65a59832a7439df6a6b3 else 0)) else (if j < 349 then (if j = 348 then 0x8011e4f67e8d0beffd536361a8e15face11 else 0) else (if j = 349 then 0x801154de81894ebffd38622168c55dafe15 else 0))) else (if j < 355 then (if j < 354 then (if j = 352 then 0x800f14768085538ffd15602198b151b3a18 else 0) else (if j = 354 then 0x800754429c80920ffd2f546278a51ac4e2d else 0)) else (if j < 357 then (if j = 355 then 0x800253f2828351dffd5850e338a8fbcbe2f else 0) else (if j < 358 then (if j = 357 then 0x800014ba7e7c107e65c34ee4386cfacc635 else 0) else (if j = 358 then 0x800223daa277103ffd884d639894f0cfe37 else 0))))) else (if j < 450 then (if j < 440 then (if j < 374 then (if j = 359 then 0x8000144a6b7c124dedf34f639880f0cda3f else 0) else (if j = 374 then 0x800014828474935d51ff5024685cf4ca63f else 0)) else (if j < 441 then (if j = 440 then 0x803ff73ccac26059e1dd5f28883edf31e46 else 0) else (if j < 442 then (if j = 441 then 0x800014d66579cece36074ce35864f3d1e40 else 0) else (if j = 442 then 0x8000147e6a7c4d7e76134d23c848f3d2a39 else 0)))) else (if j < 454 then (if j < 451 then (if j = 450 then 0x8000159a6a718ead123d4de3d82503ce242 else 0) else (if j = 451 then 0x8000158e447bd1fbc65b5423f83510c423f else 0)) else (if j < 455 then (if j = 454 then 0x8000160e6d72d0db16735324b80d17c2e40 else 0) else (if j < 510 then (if j = 455 then 0x8000162a53730fcb628452a407f51bc5247 else 0) else (if j = 510 then 0x8000196d8a73191c5da8bca9a4760069dad else 0))))))) else (if j < 677 then (if j < 662 then (if j < 585 then (if j < 516 then (if j < 514 then (if j = 513 then 0x800017667c5f4ed9eec289a5e42f1850624 else 0) else (if j = 514 then 0x8000178a7a628ec942d989a5d4371053221 else 0)) else (if j < 584 then (if j = 516 then 0x800017da845159d836958e66746b0949e1f else 0) else (if j = 584 then 0x8004951e608483cffe047ca444f2d964a30 else 0))) else (if j < 594 then (if j < 589 then (if j = 585 then 0x80001516697902beda867fe4f41b1f59638 else 0) else (if j = 589 then 0x800015e64e7b054d629980a4e437125ba33 else 0)) else (if j < 598 then (if j = 594 then 0x800016865f64909aaeb68765243b1c5162f else 0) else (if j < 661 then (if j = 598 then 0x800017626b5a125926e48b6564371850624 else 0) else (if j = 661 then 0x8000187dd59365c54a128723995e3868979 else 0))))) else (if j < 672 then (if j < 665 then (if j < 664 then (if j = 662 then 0x80001989c49ca0c5a1f287237972236818a else 0) else (if j = 664 then 0x80001941e59363b585e08663c94a2f69d80 else 0)) else (if j < 667 then (if j = 665 then 0x800019820f9e22e5758c7f641982256d183 else 0) else (if j < 669 then (if j = 667 then 0x800019563b96243509927fa4696a2470976 else 0) else (if j = 669 then 0x800018adca9fa334ae2f87a3699e2a68577 else 0)))) else (if j < 674 then (if j < 673 then (if j = 672 then 0x8038b057ff369a19a30174eca6a1354eb52 else 0) else (if j = 673 then 0x803851b7ff2e1d38b6d9722be6912454b64 else 0)) else (if j < 675 then (if j = 674 then 0x8038e007c653da893eec74abb6912854358 else 0) else (if j < 676 then (if j = 675 then 0x80381007be55db291eeb742c76792652f59 else 0) else (if j = 676 then 0x8037200790611889aaf074eaa6954c54f3f else 0)))))) else (if j < 686 then (if j < 681 then (if j < 679 then (if j < 678 then (if j = 677 then 0x803c7007dc4898f94f186eabf6411b4fb9d else 0) else (if j = 678 then 0x803bb213ff249d3853036b6c662d08527b1 else 0)) else (if j < 680 then (if j = 679 then 0x803b0007da4859f937126eeca6311b4eb99 else 0) else (if j = 680 then 0x803ff143655318386362662be5d5024f7f1 else 0))) else (if j < 683 then (if j < 682 then (if j = 681 then 0x803bc007677019f86b1b6d2b96110c55ba6 else 0) else (if j = 682 then 0x8036b007357dd9f916e973aa76753c59348 else 0)) else (if j < 684 then (if j = 683 then 0x8039800728839818df0b706a065d2e5976f else 0) else (if j < 685 then (if j = 684 then 0x803f041aed405c276f73626bd5ccf353bff else 0) else (if j = 685 then 0x803af007167f9818ef2a6cead619275439a else 0))))) else (if j < 716 then (if j < 710 then (if j < 687 then (if j = 686 then 0x803ac00691a7198803366c6a96050a5cb9a else 0) else (if j = 687 then 0x80386006b89ed8b8c70c7069a651345cb60 else 0)) else (if j < 713 then (if j = 710 then 0x803ffb3daf781a4416fbcb9de7554f6e616 else 0) else (if j < 715 then (if j = 713 then 0x803f33b22e8a992637a1612a25b0f35bbff else 0) else (if j = 715 then 0x803ff18625abd5676b9c62e9e5c50258bf3 else 0)))) else (if j < 718 then (if j < 717 then (if j = 716 then 0x803fa156789356181b7f632be5a0fa51fff else 0) else (if j = 717 then 0x803f322d89bf594693b861ea859cde5e7ff else 0)) else (if j < 719 then (if j = 718 then 0x803e85752ca898b60fcd5e28b5d0fc603ff else 0) else (if j < 762 then (if j = 719 then 0x803ff4a14eb6d765b7d05ea77630e065bfb else 0) else (if j = 762 then 0x803ff3de6d97e3868e6171e76567a316a6d else 0))))))))

private theorem pass000 :
    segment (fun k => checkPair 45 oHint uHint (45+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 45 oHint uHint (45+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 45 oHint uHint (45+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 45 oHint uHint (45+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 45 oHint uHint (45+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 45 oHint uHint (45+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 45 oHint uHint (45+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 45 oHint uHint (45+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 45 oHint uHint (45+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 45 oHint uHint (45+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 45 oHint uHint (45+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 45 oHint uHint (45+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 45 oHint uHint (45+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 45 oHint uHint (45+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 45 oHint uHint (45+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 45 oHint uHint (45+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 45 oHint uHint (45+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 45 oHint uHint (45+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 45 oHint uHint (45+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 45 oHint uHint (45+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 45 oHint uHint (45+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 45 oHint uHint (45+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 45 oHint uHint (45+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 45 oHint uHint (45+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 45 oHint uHint (45+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 45 oHint uHint (45+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 45 oHint uHint (45+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 45 oHint uHint (45+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 45 oHint uHint (45+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 45 oHint uHint (45+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 45 oHint uHint (45+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 45 oHint uHint (45+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 45 oHint uHint (45+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 45 oHint uHint (45+k)) 528 16 := by
  decide +kernel


private theorem pass544 :
    segment (fun k => checkPair 45 oHint uHint (45+k)) 544 16 := by
  decide +kernel


private theorem pass560 :
    segment (fun k => checkPair 45 oHint uHint (45+k)) 560 16 := by
  decide +kernel


private theorem pass576 :
    segment (fun k => checkPair 45 oHint uHint (45+k)) 576 16 := by
  decide +kernel


private theorem pass592 :
    segment (fun k => checkPair 45 oHint uHint (45+k)) 592 16 := by
  decide +kernel


private theorem pass608 :
    segment (fun k => checkPair 45 oHint uHint (45+k)) 608 16 := by
  decide +kernel


private theorem pass624 :
    segment (fun k => checkPair 45 oHint uHint (45+k)) 624 16 := by
  decide +kernel


private theorem pass640 :
    segment (fun k => checkPair 45 oHint uHint (45+k)) 640 16 := by
  decide +kernel


private theorem pass656 :
    segment (fun k => checkPair 45 oHint uHint (45+k)) 656 16 := by
  decide +kernel


private theorem pass672 :
    segment (fun k => checkPair 45 oHint uHint (45+k)) 672 16 := by
  decide +kernel


private theorem pass688 :
    segment (fun k => checkPair 45 oHint uHint (45+k)) 688 16 := by
  decide +kernel


private theorem pass704 :
    segment (fun k => checkPair 45 oHint uHint (45+k)) 704 16 := by
  decide +kernel


private theorem pass720 :
    segment (fun k => checkPair 45 oHint uHint (45+k)) 720 16 := by
  decide +kernel


private theorem pass736 :
    segment (fun k => checkPair 45 oHint uHint (45+k)) 736 2 := by
  decide +kernel


theorem checked : Rows 45 46 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 (append_segment pass048 pass064))) (append_segment (append_segment pass080 (append_segment pass096 pass112)) (append_segment pass128 (append_segment pass144 pass160)))) (append_segment (append_segment (append_segment pass176 (append_segment pass192 pass208)) (append_segment pass224 (append_segment pass240 pass256))) (append_segment (append_segment pass272 (append_segment pass288 pass304)) (append_segment pass320 (append_segment pass336 pass352))))) (append_segment (append_segment (append_segment (append_segment pass368 (append_segment pass384 pass400)) (append_segment pass416 (append_segment pass432 pass448))) (append_segment (append_segment pass464 (append_segment pass480 pass496)) (append_segment pass512 (append_segment pass528 pass544)))) (append_segment (append_segment (append_segment pass560 (append_segment pass576 pass592)) (append_segment pass608 (append_segment pass624 pass640))) (append_segment (append_segment pass656 (append_segment pass672 pass688)) (append_segment pass704 (append_segment pass720 pass736))))))

end Row045

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
