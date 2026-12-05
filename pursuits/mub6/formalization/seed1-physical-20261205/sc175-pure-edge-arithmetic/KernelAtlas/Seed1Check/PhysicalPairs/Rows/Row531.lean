import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row531

private def oHint (j : Nat) : Nat := (if j < 569 then (if j < 565 then (if j < 563 then (if j = 562 then 0x4d6787b7ff598ef61a312529d5e2207d73c else 0) else (if j < 564 then (if j = 563 then 0x4c2807b7ff4e4f064a54226ba5a2117fb40 else 0) else (if j = 564 then 0x49e867c3ff490fa63e5e20eba5ca147af4b else 0))) else (if j < 567 then (if j < 566 then (if j = 565 then 0x4b68883bff51cf05de3e1f6c65ba1380b33 else 0) else (if j = 566 then 0x4627e81fff478ca622821b6e6586167cf3c else 0)) else (if j < 568 then (if j = 567 then 0x4d26c857ff60ccb5c225232a460a337e31b else 0) else (if j = 568 then 0x48a7e8a7ff554c05b24e1dae05961780f23 else 0)))) else (if j < 572 then (if j < 570 then (if j = 569 then 0x4b66e82bff580bc61e4d23abc5b21f7ef29 else 0) else (if j < 571 then (if j = 570 then 0x4c29179bff4e10d63a4225ac2575f28134e else 0) else (if j = 571 then 0x4b67f807ff554d961a4623ad155e0383733 else 0))) else (if j < 574 then (if j < 573 then (if j = 572 then 0x4ca7975bff564e966e472a2aa57e047e34b else 0) else (if j = 573 then 0x4ee7d803ff5fcf35ce15276af5a60d83b2a else 0)) else (if j < 773 then (if j = 574 then 0x49a7c7ffff594eb5b63d22eb95ba157d73c else 0) else (if j = 773 then 0x60ed22979e52d42c2e1e1dbff56d5acf19b else 0)))))

private def uHint (j : Nat) : Nat := (if j < 647 then (if j < 581 then (if j < 578 then (if j < 576 then (if j = 575 then 0x803ff4c26b7b61bb59889c284511ce62671 else 0) else (if j < 577 then (if j = 576 then 0x803ff3ee95815edd19389be774d5c963a8d else 0) else (if j = 577 then 0x803ff4a6717399fd09b695e93559d85c675 else 0))) else (if j < 579 then (if j = 578 then 0x803ff50a55785c1c65ad9e27151df85f25c else 0) else (if j < 580 then (if j = 579 then 0x803ff3c28675da5df98da1a614f1ee5fe6f else 0) else (if j = 580 then 0x803ff486686a150df2019c679579fe58259 else 0)))) else (if j < 631 then (if j < 582 then (if j = 581 then 0x803ff49a7988557ecd3496a744e9e660a8d else 0) else (if j < 583 then (if j = 582 then 0x803ff5923c81d1fe2dab9527c556075aa69 else 0) else (if j = 583 then 0x803f646e68808eaffd8e9ce5a5160a5ce6f else 0))) else (if j < 632 then (if j = 631 then 0x803ff9e07e72765861c97b7977a09c8b1cf else 0) else (if j < 646 then (if j = 632 then 0x803ff6fc9c94eaa83a9b823a2770b07bddb else 0) else (if j = 646 then 0x803ff45227901d0cf17893aa84e5d560e78 else 0))))) else (if j < 653 then (if j < 650 then (if j < 648 then (if j = 647 then 0x803ff3368580196e6d7b95a99505c75f28b else 0) else (if j < 649 then (if j = 648 then 0x803ff2fe7878142f75c79ca7c525eb5ae71 else 0) else (if j = 649 then 0x803b53c6698a0fbffd8094e62555ee63678 else 0))) else (if j < 651 then (if j = 650 then 0x803ff3f6268ed32f05aa932a0511ec5ba74 else 0) else (if j < 652 then (if j = 651 then 0x803ff46a0d8f161e91959c2794d20c5da60 else 0) else (if j = 652 then 0x803ff3e21c7a987dbe099fe8552a0b59e40 else 0)))) else (if j < 656 then (if j < 654 then (if j = 653 then 0x803b94a63186c9dffde897a605aa165b652 else 0) else (if j < 655 then (if j = 654 then 0x803c83f62d94112ffd719925f4fe0462e6d else 0) else (if j = 655 then 0x8034d4ba3d8cc9affdc392e3b6020967a51 else 0))) else (if j < 657 then (if j = 656 then 0x803474661c8d4aeffde396a3860a1765e3c else 0) else (if j < 731 then (if j = 657 then 0x8032653a0b99071ffdcd8fa3863e1068249 else 0) else (if j = 731 then 0x8002eb9204006b68d634431e895a569b5f1 else 0))))))

private theorem pass000 :
    segment (fun k => checkPair 531 oHint uHint (531+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 531 oHint uHint (531+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 531 oHint uHint (531+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 531 oHint uHint (531+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 531 oHint uHint (531+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 531 oHint uHint (531+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 531 oHint uHint (531+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 531 oHint uHint (531+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 531 oHint uHint (531+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 531 oHint uHint (531+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 531 oHint uHint (531+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 531 oHint uHint (531+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 531 oHint uHint (531+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 531 oHint uHint (531+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 531 oHint uHint (531+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 531 oHint uHint (531+k)) 240 12 := by
  decide +kernel


theorem checked : Rows 531 532 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 pass048)) (append_segment (append_segment pass064 pass080) (append_segment pass096 pass112))) (append_segment (append_segment (append_segment pass128 pass144) (append_segment pass160 pass176)) (append_segment (append_segment pass192 pass208) (append_segment pass224 pass240))))

end Row531

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
