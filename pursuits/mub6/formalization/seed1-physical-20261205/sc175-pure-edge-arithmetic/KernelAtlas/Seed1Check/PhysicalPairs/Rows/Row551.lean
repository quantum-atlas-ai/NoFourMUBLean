import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row551

private def oHint (j : Nat) : Nat := (if j < 569 then (if j < 566 then (if j < 564 then (if j = 562 then 0x4ba76807ff578e55725b2ce6d6864a6eb32 else 0) else (if j < 565 then (if j = 564 then 0x486887efff438f85969328e8266e456bf44 else 0) else (if j = 565 then 0x4928788fff4e4e651e7124e95672447172b else 0))) else (if j < 567 then (if j = 566 then 0x42a7e857ff428c156abf20aaf64a4f6bf37 else 0) else (if j < 568 then (if j = 567 then 0x4c26d8bbff5f4b85264b2b6776ae5a6fb12 else 0) else (if j = 568 then 0x46e7e903ff52cb34f67c236b065a467171b else 0)))) else (if j < 572 then (if j < 570 then (if j = 569 then 0x4866b89bff564a755e7c27692672506f720 else 0) else (if j < 571 then (if j = 570 then 0x4ae8f7dfff4910d576762ae9062a2173b45 else 0) else (if j = 571 then 0x4827b873ff530ca5467825aa762e3474b2b else 0))) else (if j < 573 then (if j = 572 then 0x4ae747b3ff534e35b2732fa7e6322f70b40 else 0) else (if j < 574 then (if j = 573 then 0x4d679873ff5e8e85063c2c6856623675f1e else 0) else (if j = 574 then 0x4a68083bff54ce6532662be8865a3b70331 else 0)))))

private def uHint (j : Nat) : Nat := (if j < 658 then (if j < 609 then (if j < 578 then (if j < 576 then (if j = 575 then 0x803ff49e9c77226b057dcfa385a9134fece else 0) else (if j < 577 then (if j = 576 then 0x803ff3e2bd7da02c9d2dd06235751251ae6 else 0) else (if j = 577 then 0x803ff47aa06fdafcb9a7cb23f5e5204a2d2 else 0))) else (if j < 580 then (if j < 579 then (if j = 578 then 0x803ff4de85745cdc21a0d421a5a13b4bec2 else 0) else (if j = 579 then 0x803ff3beab729bdd7d80d6a07585374decf else 0)) else (if j < 581 then (if j = 580 then 0x803ff45e9467161da9efd16205f948462bb else 0) else (if j = 581 then 0x803ff47aa48456fe6925cee1557d2e4ceee else 0)))) else (if j < 632 then (if j < 612 then (if j = 609 then 0x8036768132561b8ffe215b6886416de457e else 0) else (if j < 631 then (if j = 612 then 0x8037061d535cdc1ffdf46125a60580e7185 else 0) else (if j = 631 then 0x803ff8f47b79375911ad71bb28f4529f57d else 0))) else (if j < 647 then (if j < 646 then (if j = 632 then 0x803ff594a49f6c08f67c70fd28cc759297b else 0) else (if j = 646 then 0x803ff4225e8b5d7cb16cc8a5457d1e4ded4 else 0)) else (if j < 652 then (if j = 647 then 0x803ff32eaf7c5abdf96dcaa415a5144d6e1 else 0) else (if j = 652 then 0x803ff3ba4f7698ad89fcd462b5a955476a6 else 0))))) else (if j < 738 then (if j < 724 then (if j < 710 then (if j = 658 then 0x803ff2863688d71fd99cbfe085ada147acc else 0) else (if j < 711 then (if j = 710 then 0x803f875e007bc9967bff3a6eb7c23f69e56 else 0) else (if j = 711 then 0x80001d1d288865b55dc5de10b8f9e14ce29 else 0))) else (if j < 729 then (if j < 726 then (if j = 724 then 0x800014c507a9a4e98270715bc8c58795673 else 0) else (if j = 726 then 0x800013fd2e9da5aa466e6cdaf8bd9c98e70 else 0)) else (if j < 731 then (if j = 729 then 0x800015c56d7be4ba06666c5a18cdba96268 else 0) else (if j = 731 then 0x80001b420004eb18e23974971909eb8b262 else 0)))) else (if j < 764 then (if j < 751 then (if j = 738 then 0x80001429cd79e47a92566e19e8c9b597267 else 0) else (if j < 763 then (if j = 751 then 0x80145ffc9d6125552a3fb5d4b82df662653 else 0) else (if j = 763 then 0x80001ed53f6ea704e1afe68f08fddb48a36 else 0))) else (if j < 769 then (if j < 765 then (if j = 764 then 0x80037ffd4854e61491e5e38f68ddd44ae43 else 0) else (if j = 765 then 0x80035ffd6e48a80481d3dfcfa8d9d94c244 else 0)) else (if j < 775 then (if j = 769 then 0x80001ec928732414e1e7e5cf88edd449a38 else 0) else (if j = 775 then 0x80001d215b8225f4c5cbdad038f9e74ee2f else 0))))))

private theorem pass000 :
    segment (fun k => checkPair 551 oHint uHint (551+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 551 oHint uHint (551+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 551 oHint uHint (551+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 551 oHint uHint (551+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 551 oHint uHint (551+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 551 oHint uHint (551+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 551 oHint uHint (551+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 551 oHint uHint (551+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 551 oHint uHint (551+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 551 oHint uHint (551+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 551 oHint uHint (551+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 551 oHint uHint (551+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 551 oHint uHint (551+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 551 oHint uHint (551+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 551 oHint uHint (551+k)) 224 8 := by
  decide +kernel


theorem checked : Rows 551 552 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment (append_segment pass048 pass064) (append_segment pass080 pass096))) (append_segment (append_segment (append_segment pass112 pass128) (append_segment pass144 pass160)) (append_segment (append_segment pass176 pass192) (append_segment pass208 pass224))))

end Row551

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
