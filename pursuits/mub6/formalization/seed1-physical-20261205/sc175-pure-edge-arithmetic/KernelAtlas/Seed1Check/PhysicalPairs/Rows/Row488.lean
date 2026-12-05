import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row488

private def oHint (_ : Nat) : Nat := 0

private def uHint (j : Nat) : Nat := (if j < 655 then (if j < 581 then (if j < 563 then (if j < 544 then (if j < 531 then (if j = 519 then 0x803ff74de1a310db69d8a95b27e6df46db7 else 0) else (if j = 531 then 0x80001832e193d45ab0d4816e9a54f79712c else 0)) else (if j < 551 then (if j = 544 then 0x800018aa5093191a5d1281ec99b90e98555 else 0) else (if j = 551 then 0x80001b469d89cc99ad3a7a3079a10a93d4d else 0))) else (if j < 565 then (if j < 564 then (if j = 563 then 0x8000183967686589a62a865cd739f48e21b else 0) else (if j = 564 then 0x8000182db856e5d9ba18875bc71a188d611 else 0)) else (if j < 566 then (if j = 565 then 0x80001829d466660969cf889c96b2258de0a else 0) else (if j < 570 then (if j = 566 then 0x80001735e46265fa29df851c76d22091208 else 0) else (if j = 570 then 0x8000180d846da768de17861cf70e0d89e1d else 0))))) else (if j < 648 then (if j < 630 then (if j < 583 then (if j = 581 then 0x800017ce338acdfcd5947f69197d3996189 else 0) else (if j = 583 then 0x800017624490873dbdb87d29997d4298579 else 0)) else (if j < 631 then (if j = 630 then 0x8000169a7b845256572367f1a8590b70e5c else 0) else (if j < 632 then (if j = 631 then 0x8000186e755fd8184a6b6ff14819147064a else 0) else (if j = 632 then 0x80001362919fc5bae70665b1c870e57a261 else 0)))) else (if j < 650 then (if j < 649 then (if j = 648 then 0x800016d23988cd1d79b9802929454497984 else 0) else (if j = 649 then 0x800016f2358ec65ef1ab802a59512b97588 else 0)) else (if j < 653 then (if j = 650 then 0x800017460c90ce6d45a1806859514398d87 else 0) else (if j < 654 then (if j = 653 then 0x800016fe3798037ed9b47e694955459bd73 else 0) else (if j = 654 then 0x800016d6219ac79dfdbf7c69c9954796178 else 0)))))) else (if j < 668 then (if j < 662 then (if j < 657 then (if j < 656 then (if j = 655 then 0x8006a6c63097401f81d77ee8d9015c94194 else 0) else (if j = 656 then 0x800616222b9f801f89e17d28b9157094983 else 0)) else (if j < 659 then (if j = 657 then 0x800a36ca119f801f95d07fa748dd769259f else 0) else (if j < 661 then (if j = 659 then 0x80369635a0e515561e625fa61ffd4557980 else 0) else (if j = 661 then 0x8036a5ed88e698d556805da69ffd4758978 else 0)))) else (if j < 664 then (if j < 663 then (if j = 662 then 0x8036d7799deb129596465be5bffd435d183 else 0) else (if j = 663 then 0x8036f645a3e75255ce9460650ffd545a573 else 0)) else (if j < 665 then (if j = 664 then 0x80362709a3e815b56e425ca60ffd425c17f else 0) else (if j < 666 then (if j = 665 then 0x803707c1b6e954d5a5fa5a668ffd325c590 else 0) else (if j = 666 then 0x8036a739cce8d0a5da405f651ffd465c97e else 0))))) else (if j < 736 then (if j < 710 then (if j < 669 then (if j = 668 then 0x80370669c1e516d5d22f5de65ffd3a58d89 else 0) else (if j = 669 then 0x8037666192e8d5c50a945d65affd4e5b976 else 0)) else (if j < 730 then (if j = 710 then 0x803fb245bba6d8c643ffc91be9f9ea9a84e else 0) else (if j < 733 then (if j = 730 then 0x80001d4b0700a664662abba195121d6121b else 0) else (if j = 733 then 0x80001a1aa03a2205be65ade2a5760f6222f else 0)))) else (if j < 742 then (if j < 741 then (if j = 736 then 0x80001c4aee116414fa3fb96235560d60e19 else 0) else (if j = 741 then 0x80368e7d8674d9148257ffe107216664d31 else 0)) else (if j < 743 then (if j = 742 then 0x8036fe815b6259251aa3ffe1d72d576592c else 0) else (if j < 759 then (if j = 743 then 0x80376e65977c9805061dffe176f96d6153a else 0) else (if j = 759 then 0x80371e81a86e96b4fa55ffe0e7196c64930 else 0)))))))

private theorem pass000 :
    segment (fun k => checkPair 488 oHint uHint (488+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 488 oHint uHint (488+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 488 oHint uHint (488+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 488 oHint uHint (488+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 488 oHint uHint (488+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 488 oHint uHint (488+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 488 oHint uHint (488+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 488 oHint uHint (488+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 488 oHint uHint (488+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 488 oHint uHint (488+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 488 oHint uHint (488+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 488 oHint uHint (488+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 488 oHint uHint (488+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 488 oHint uHint (488+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 488 oHint uHint (488+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 488 oHint uHint (488+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 488 oHint uHint (488+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 488 oHint uHint (488+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 488 oHint uHint (488+k)) 288 7 := by
  decide +kernel


theorem checked : Rows 488 489 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 pass048)) (append_segment (append_segment pass064 pass080) (append_segment pass096 (append_segment pass112 pass128)))) (append_segment (append_segment (append_segment pass144 pass160) (append_segment pass176 (append_segment pass192 pass208))) (append_segment (append_segment pass224 pass240) (append_segment pass256 (append_segment pass272 pass288)))))

end Row488

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
