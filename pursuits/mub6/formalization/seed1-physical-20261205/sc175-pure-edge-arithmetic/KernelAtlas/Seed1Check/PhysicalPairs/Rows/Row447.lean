import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row447

private def oHint (_ : Nat) : Nat := 0

private def uHint (j : Nat) : Nat := (if j < 558 then (if j < 513 then (if j < 483 then (if j < 480 then (if j < 478 then (if j = 477 then 0x800019161d5ee298f5c19e5dd672107f602 else 0) else (if j < 479 then (if j = 478 then 0x800017c62f63a77811d998dc2706227edfd else 0) else (if j = 479 then 0x800017da146d239939be99dc06d21a849f9 else 0))) else (if j < 481 then (if j = 480 then 0x800017821d67e878fda1961c07162c81df2 else 0) else (if j < 482 then (if j = 481 then 0x800017a9eb76a4384dfd979b46ce2e81e05 else 0) else (if j = 482 then 0x80001815d9682618d1f194dc46ae2e8160a else 0)))) else (if j < 486 then (if j < 484 then (if j = 483 then 0x800017fa4d4ca828bdd596dd470e0a80605 else 0) else (if j < 485 then (if j = 484 then 0x800018ca0d5863495dd8989da6860d82e0c else 0) else (if j = 485 then 0x80001641e278a858b5fe9099e7363c85202 else 0))) else (if j < 511 then (if j = 486 then 0x8000185de16d60e91603971c36821c83e14 else 0) else (if j < 512 then (if j = 511 then 0x800035e28b970e2ffcbb746a2935689f571 else 0) else (if j = 512 then 0x8003f5e6808eceeffcdb79a958ed669a18f else 0))))) else (if j < 538 then (if j < 528 then (if j < 520 then (if j = 513 then 0x8000165e7b94d14dc9117328f92d7ea116b else 0) else (if j < 521 then (if j = 520 then 0x800017eb0882140ae1047baf3879569415e else 0) else (if j = 521 then 0x800017f6b586173ab51a7ceda8755697968 else 0))) else (if j < 529 then (if j = 528 then 0x800019c28d719669c56c7e2ec7b1748f17f else 0) else (if j < 530 then (if j = 529 then 0x800019167e829979ad337fadb8195f90d81 else 0) else (if j = 530 then 0x80001886598259c9917f7f2c581d7491581 else 0)))) else (if j < 554 then (if j < 541 then (if j = 538 then 0x800018a9d95c25b921e9965925d664959e7 else 0) else (if j < 542 then (if j = 541 then 0x80001859976466b94207935a15ee4e959f2 else 0) else (if j = 542 then 0x800017e5f56ba878b9ae9799f5767c93ddb else 0))) else (if j < 555 then (if j = 554 then 0x8000187e4158e4f9a1859a98856284995ce else 0) else (if j < 556 then (if j = 555 then 0x8000181a7368a4f9214b9c99351e91981c6 else 0) else (if j = 556 then 0x80001811f457e879adb59659557a80971d7 else 0)))))) else (if j < 593 then (if j < 586 then (if j < 561 then (if j < 559 then (if j = 558 then 0x8000177e3f706748c57998da153e8a955cf else 0) else (if j < 560 then (if j = 559 then 0x8000171a1465676979bb939a258679969de else 0) else (if j = 560 then 0x800017c6635826f9f55f9899051a9a9a1c8 else 0))) else (if j < 575 then (if j = 561 then 0x80001836036025f9a5a69759857a71999d7 else 0) else (if j < 585 then (if j = 575 then 0x803ff79d628e12ecbe23d017b6d6854c1dd else 0) else (if j = 585 then 0x8009d50a749bcecffced77a7d8b99f9858c else 0)))) else (if j < 590 then (if j < 588 then (if j = 586 then 0x800a15da7197ce9ffccd7ae768a58c97da0 else 0) else (if j < 589 then (if j = 588 then 0x800c15de6791cd8ffcff7e26f87587951b4 else 0) else (if j = 589 then 0x8001956275a68cdffcc87029c9398ca095e else 0))) else (if j < 591 then (if j = 590 then 0x8000160660a1d14f949974e8e92175a1574 else 0) else (if j < 592 then (if j = 591 then 0x800076267097114ffc92796909055a9f588 else 0) else (if j = 592 then 0x800215325fa54e7ffcd370a92931849e17c else 0))))) else (if j < 670 then (if j < 599 then (if j < 594 then (if j = 593 then 0x800ae61a4e9acc6ffcf678e748a98a949b6 else 0) else (if j < 595 then (if j = 594 then 0x8000154e749692dec0fe7568b9097ca0d72 else 0) else (if j = 595 then 0x800016724d9e931d8d06732819258ba156e else 0))) else (if j < 602 then (if j = 599 then 0x80001a5e947b5259f14d7ceee7b56a9317a else 0) else (if j < 658 then (if j = 602 then 0x80001a3a917952995d837caec7ad7b8ed7d else 0) else (if j = 658 then 0x803cd5993294c95ffe7db5d88732984be17 else 0)))) else (if j < 765 then (if j < 671 then (if j = 670 then 0x803ff459eab1dac42382bad98a89e4a4868 else 0) else (if j < 764 then (if j = 671 then 0x803ff2a9c6a6a2c5836abe985abdc2ad863 else 0) else (if j = 764 then 0x80001ca6f90363a4f25cb66065362b6661b else 0))) else (if j < 766 then (if j = 765 then 0x8005ad02f30064c50a3eaf6065b6256a610 else 0) else (if j < 778 then (if j = 766 then 0x8037aea5ab6a1506661bffe037ad6268114 else 0) else (if j = 778 then 0x8037cebd9a6ad774e25effdf47d55c6c110 else 0)))))))

private theorem pass000 :
    segment (fun k => checkPair 447 oHint uHint (447+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 447 oHint uHint (447+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 447 oHint uHint (447+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 447 oHint uHint (447+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 447 oHint uHint (447+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 447 oHint uHint (447+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 447 oHint uHint (447+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 447 oHint uHint (447+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 447 oHint uHint (447+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 447 oHint uHint (447+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 447 oHint uHint (447+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 447 oHint uHint (447+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 447 oHint uHint (447+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 447 oHint uHint (447+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 447 oHint uHint (447+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 447 oHint uHint (447+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 447 oHint uHint (447+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 447 oHint uHint (447+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 447 oHint uHint (447+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 447 oHint uHint (447+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 447 oHint uHint (447+k)) 320 16 := by
  decide +kernel


theorem checked : Rows 447 448 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 (append_segment pass048 pass064))) (append_segment (append_segment pass080 pass096) (append_segment pass112 (append_segment pass128 pass144)))) (append_segment (append_segment (append_segment pass160 pass176) (append_segment pass192 (append_segment pass208 pass224))) (append_segment (append_segment pass240 (append_segment pass256 pass272)) (append_segment pass288 (append_segment pass304 pass320)))))

end Row447

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
