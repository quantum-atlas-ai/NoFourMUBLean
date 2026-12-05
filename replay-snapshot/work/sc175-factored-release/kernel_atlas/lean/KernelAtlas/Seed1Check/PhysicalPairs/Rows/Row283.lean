import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row283

private def oHint (j : Nat) : Nat := (if j < 589 then (if j < 517 then (if j < 513 then (if j < 509 then (if j = 460 then 0x8272b564a099992ffe0a7f49be9e3b7c597 else 0) else (if j < 511 then (if j = 509 then 0x7f7255747897197ffe327e0b7e12347a9b2 else 0) else (if j = 511 then 0xc6edbcf95f748abffce3be94569859fb1d1 else 0))) else (if j < 515 then (if j < 514 then (if j = 513 then 0xcaed8cf95e6ccccfc0f1c1d4b69475ffd91 else 0) else (if j = 514 then 0xd16ecd454f670dcfe8ebca94166499ffd62 else 0)) else (if j < 516 then (if j = 515 then 0xd0302d59376a0c1ffd09d312f69c65f9590 else 0) else (if j = 516 then 0xc7afed61316ccd7f1924c61426e826ffdc2 else 0)))) else (if j < 585 then (if j < 519 then (if j = 517 then 0xcceffd552f6e8d8ffce8d154963434fd9b7 else 0) else (if j < 584 then (if j = 519 then 0xd0f00d093465ce2ffd11d813768caeef159 else 0) else (if j = 584 then 0xb2292b0997828c8ffcd2a617c6e0c5e0deb else 0))) else (if j < 587 then (if j < 586 then (if j = 585 then 0xc0ab9c1d7e74ce6ffcc0af9696ac79ff9b5 else 0) else (if j = 586 then 0xbfac1c596b7acb3ffcddb6d636985bf91da else 0)) else (if j < 588 then (if j = 587 then 0xb0694b3d7f89870ffd16a79826c8b2dedfd else 0) else (if j = 588 then 0xbf6ebd1d397f091ffcefba9456e401ffa12 else 0))))) else (if j < 597 then (if j < 592 then (if j < 590 then (if j = 589 then 0xc4eb9c817c6f916f8caab456f64097ffd98 else 0) else (if j < 591 then (if j = 590 then 0xc56cdc9d5f72509fa4bbbd57960064ffdab else 0) else (if j = 591 then 0xc4ef1d3536768d5fa8e0c355666017ffdea else 0))) else (if j < 595 then (if j < 594 then (if j = 592 then 0xc0ab8c897f6e949e8cb7af5896147dffdb7 else 0) else (if j = 594 then 0xc1acec9d606a11ce7d12b5d7b6946cffd9b else 0)) else (if j < 596 then (if j = 595 then 0xc76cccb15f6b126f24d7bf17f60087ffd7d else 0) else (if j = 596 then 0xccaead19506d4edffcc6c715a5fc6dff59e else 0)))) else (if j < 697 then (if j < 633 then (if j < 598 then (if j = 597 then 0xc5af8d0d3c6911bead14c056e66851ffda2 else 0) else (if j = 598 then 0xccefad25376050cf0d2ec99616948affd48 else 0)) else (if j < 643 then (if j = 633 then 0x4ee326ac87e618b86aa078956ad8865ebff else 0) else (if j = 643 then 0x46d01238e2b25728fbff39596ec1d26ee5e else 0))) else (if j < 708 then (if j < 707 then (if j = 697 then 0x4bdcb650baf853e76ec98117bab004703ff else 0) else (if j = 707 then 0x484ec1150eba987897ff3f56aee19372a9a else 0)) else (if j < 709 then (if j = 708 then 0x4b8cf19500b09868e3ff34183f19cd78a4e else 0) else (if j = 709 then 0x4acd10d0f4b69a590bff3d17ded5ab7766a else 0))))))

private def uHint (j : Nat) : Nat := (if j < 477 then (if j < 364 then (if j < 303 then (if j < 296 then (if j < 294 then (if j = 293 then 0x80001ba94a6365b6125eba5985be8c53e31 else 0) else (if j < 295 then (if j = 294 then 0x80001bdd8e67aad45e15b99975c27556e43 else 0) else (if j = 295 then 0x80001bf16b66ef7525bab95905ba7256e52 else 0))) else (if j < 301 then (if j < 297 then (if j = 296 then 0x80001ba5ad6e30d4159ab698f5da6c57e5b else 0) else (if j = 297 then 0x80001ae9b87b6f74f568b119a63e575ea47 else 0)) else (if j < 302 then (if j = 301 then 0x80001b15936768d56223b419a5f28356a3d else 0) else (if j = 302 then 0x80001b717b5adfe65aa8b999b5be9553628 else 0)))) else (if j < 360 then (if j < 332 then (if j < 304 then (if j = 303 then 0x80001c057e5069858244bbd915968a52e43 else 0) else (if j = 304 then 0x80001b21cb666c8555b2b55995fe675a246 else 0)) else (if j < 345 then (if j = 332 then 0x80001b5d95616aa651cbb81985e66e5923d else 0) else (if j = 345 then 0x8000165e9a9b567a855074e7b91127ae988 else 0))) else (if j < 362 then (if j < 361 then (if j = 360 then 0x803ff6fb3358d96c11009f1617412573751 else 0) else (if j = 361 then 0x803ff7f6eb50993b815599566729366bf77 else 0)) else (if j < 363 then (if j = 362 then 0x803ff69eda641efb81109b57d7050675b6a else 0) else (if j = 363 then 0x803ff53f125d5eacb102a3574754f873f52 else 0))))) else (if j < 376 then (if j < 368 then (if j < 366 then (if j < 365 then (if j = 364 then 0x803ff78a9b649dda9962991787251177361 else 0) else (if j = 365 then 0x803ff71ec3579c2b8967a0d657910a76f41 else 0)) else (if j < 367 then (if j = 366 then 0x803ff6eb05489cec71259b97073d2268f7e else 0) else (if j = 367 then 0x803ff8aaa6475f2b653c9796b77d0d76f62 else 0))) else (if j < 370 then (if j < 369 then (if j = 368 then 0x803ff60ac74d5d8c817ca157077d0b6a36b else 0) else (if j = 369 then 0x803ff7de7243ddeba9b39bd6c7a9126d768 else 0)) else (if j < 371 then (if j = 370 then 0x803ff7861d5be18ac1c198584780f874b66 else 0) else (if j = 371 then 0x803ff5fe5f6ba2bb456a9d18d738df78f61 else 0)))) else (if j < 399 then (if j < 378 then (if j < 377 then (if j = 376 then 0x803ff7229f54227bd91d9cd737a4dc7f34b else 0) else (if j = 377 then 0x803ff8126354617ad1719a56f7c8e780b40 else 0)) else (if j < 398 then (if j = 378 then 0x803ff5f66153e23be9a99d568804d47c353 else 0) else (if j = 398 then 0x803e3fbcff9f535725a0ffd874f6162a27d else 0))) else (if j < 440 then (if j < 401 then (if j = 399 then 0x803d4ffd497c96a7997efe58752df530e77 else 0) else (if j = 401 then 0x803b2ffd6a60dab8555ff419a591cb3827f else 0)) else (if j < 475 then (if j = 440 then 0x800017851f9a5e8a76117022b91a16bf4be else 0) else (if j = 475 then 0x80001546378297bb7a1461a817bd1c9d678 else 0)))))) else (if j < 564 then (if j < 531 then (if j < 481 then (if j < 479 then (if j < 478 then (if j = 477 then 0x803dfffcfc8b14c7f19bfa19652dfb30e75 else 0) else (if j = 478 then 0x803ddffd008857c711a9ff593529f82ce76 else 0)) else (if j < 480 then (if j = 479 then 0x803d7ffd079092083995fb98f525f929696 else 0) else (if j = 480 then 0x803c1ffcf880da08196af75a1549e52de8d else 0))) else (if j < 484 then (if j < 482 then (if j = 481 then 0x803effb0caa6d346cdd1ffd924fa112827f else 0) else (if j = 482 then 0x803dbffcb38f18279db2f91a7539ef2ca81 else 0)) else (if j < 486 then (if j = 484 then 0x803c6ffd0a7e14b869a4f3da0571df31a89 else 0) else (if j = 486 then 0x803f3ffcdc9d4ff7c1cbfc193515fb2ae8e else 0)))) else (if j < 548 then (if j < 536 then (if j < 533 then (if j = 531 then 0x803b917a05dfac78bd2c9059ace3c80052c else 0) else (if j = 533 then 0x803ab199aadfed08b975905a1cabc500533 else 0)) else (if j < 544 then (if j = 536 then 0x803f910d55f6b077f98a8857bdefd00051a else 0) else (if j = 544 then 0x803b233921e0b03871728d5a5c8fc80053a else 0))) else (if j < 562 then (if j < 553 then (if j = 548 then 0x803d765870e46e654e2d8a5a4d03bf0052e else 0) else (if j = 553 then 0x803de7205de5ea3602218599ed83aa0053d else 0)) else (if j < 563 then (if j = 562 then 0x803ffba1d7505b34832a61aec68d21d416f else 0) else (if j = 563 then 0x803ff9a94663a105db3b66af56dd0ed1163 else 0))))) else (if j < 572 then (if j < 568 then (if j < 566 then (if j < 565 then (if j = 564 then 0x803ff959d34162b55b4f626e370d17d4166 else 0) else (if j = 565 then 0x803ff9c5ce5ea0a50ef6626e66d102d258c else 0)) else (if j < 567 then (if j = 566 then 0x803ff82dc8552266a70764ed66fd2bd2961 else 0) else (if j = 567 then 0x803ffc4e3958d554a2ce5d6e065d31d2d8b else 0))) else (if j < 570 then (if j < 569 then (if j = 568 then 0x803ff9ba0f629e857aaf61ecf69922d3d8d else 0) else (if j = 569 then 0x803ffad9c2605a45bef063ae367535d3568 else 0)) else (if j < 571 then (if j = 570 then 0x803ff9317764a654233b672e26d0ecd8d7b else 0) else (if j = 571 then 0x803ff9a16c75e1655ee6682e16810ad597a else 0)))) else (if j < 744 then (if j < 574 then (if j < 573 then (if j = 572 then 0x803ffab17a5ca014af3967ae367121d9955 else 0) else (if j = 573 then 0x803ffb59c2705db3ced5646e464102d6196 else 0)) else (if j < 632 then (if j = 574 then 0x803ffaaa25549ef406e95eac86a514dd583 else 0) else (if j = 632 then 0x8000162a42ae46188af78e6a69a53d96d22 else 0))) else (if j < 777 then (if j < 758 then (if j = 744 then 0x800019290b8160d3d79f739a3962599d977 else 0) else (if j = 758 then 0x800019051187df247b79751ab96e559cd6d else 0)) else (if j < 779 then (if j = 777 then 0x8000169ae781a0d8b9346d23f8435a4a57c else 0) else (if j = 779 then 0x800015722f85e13cd9165fe148ce45b4521 else 0)))))))

private theorem pass000 :
    segment (fun k => checkPair 283 oHint uHint (283+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 283 oHint uHint (283+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 283 oHint uHint (283+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 283 oHint uHint (283+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 283 oHint uHint (283+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 283 oHint uHint (283+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 283 oHint uHint (283+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 283 oHint uHint (283+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 283 oHint uHint (283+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 283 oHint uHint (283+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 283 oHint uHint (283+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 283 oHint uHint (283+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 283 oHint uHint (283+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 283 oHint uHint (283+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 283 oHint uHint (283+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 283 oHint uHint (283+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 283 oHint uHint (283+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 283 oHint uHint (283+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 283 oHint uHint (283+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 283 oHint uHint (283+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 283 oHint uHint (283+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 283 oHint uHint (283+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 283 oHint uHint (283+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 283 oHint uHint (283+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 283 oHint uHint (283+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 283 oHint uHint (283+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 283 oHint uHint (283+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 283 oHint uHint (283+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 283 oHint uHint (283+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 283 oHint uHint (283+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 283 oHint uHint (283+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 283 oHint uHint (283+k)) 496 4 := by
  decide +kernel


theorem checked : Rows 283 284 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 pass048)) (append_segment (append_segment pass064 pass080) (append_segment pass096 pass112))) (append_segment (append_segment (append_segment pass128 pass144) (append_segment pass160 pass176)) (append_segment (append_segment pass192 pass208) (append_segment pass224 pass240)))) (append_segment (append_segment (append_segment (append_segment pass256 pass272) (append_segment pass288 pass304)) (append_segment (append_segment pass320 pass336) (append_segment pass352 pass368))) (append_segment (append_segment (append_segment pass384 pass400) (append_segment pass416 pass432)) (append_segment (append_segment pass448 pass464) (append_segment pass480 pass496)))))

end Row283

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
