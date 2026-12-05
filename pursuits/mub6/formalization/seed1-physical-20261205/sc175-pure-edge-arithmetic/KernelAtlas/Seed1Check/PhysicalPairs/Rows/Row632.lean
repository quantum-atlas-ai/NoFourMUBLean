import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row632

private def oHint (_ : Nat) : Nat := 0

private def uHint (j : Nat) : Nat := (if j < 721 then (if j < 669 then (if j < 659 then (if j < 641 then (if j < 639 then (if j < 637 then (if j = 636 then 0x8000153d31a165f8da6a38544a71f59fec8 else 0) else (if j = 637 then 0x800015611ba3a479267536137a8209a1abd else 0)) else (if j < 640 then (if j = 639 then 0x8000152534a06618f2693794ba69f1a02c9 else 0) else (if j = 640 then 0x8000158926a26329626b3753fa5a0ea1eb3 else 0))) else (if j < 643 then (if j < 642 then (if j = 641 then 0x800014c0f3a8a5795a942f520aa609a7ace else 0) else (if j = 642 then 0x8000153d10a525092e7934d33a6a06a42c8 else 0)) else (if j < 644 then (if j = 643 then 0x80001504e4a964398a982ed19aa21aa82c4 else 0) else (if j = 644 then 0x8000157101a5e3c9667e3412da6a14a4ebe else 0)))) else (if j < 664 then (if j < 662 then (if j < 661 then (if j = 659 then 0x80001891d8835a07f65b6061c8ed749465e else 0) else (if j = 661 then 0x8000187ddc8a9c07724061a159299193239 else 0)) else (if j < 663 then (if j = 662 then 0x800018b1d6855b57c64364e1990d7d8de59 else 0) else (if j = 663 then 0x8000185de28158e81e6d5fa198a17895a70 else 0))) else (if j < 666 then (if j < 665 then (if j = 664 then 0x800018b1d587dba7b23a64e1c9197f90a46 else 0) else (if j = 665 then 0x800018c5e48cdd27221d67a219799086e33 else 0)) else (if j < 667 then (if j = 666 then 0x8000186dea87d9e7ba50636258ed828e655 else 0) else (if j = 667 then 0x80001895ea8d9c574a246a6279159b8a224 else 0))))) else (if j < 703 then (if j < 699 then (if j < 694 then (if j < 688 then (if j = 669 then 0x8000185dea8b1b97564662614901a28ee40 else 0) else (if j = 688 then 0x803ffec0df6d6a44620a3c1ccc2187b29d5 else 0)) else (if j < 698 then (if j = 694 then 0x803daffcb168a8a4720f391dbbc170bb9e0 else 0) else (if j = 698 then 0x803f0ffc7163e954ca4530dd4c8958b75fb else 0))) else (if j < 701 then (if j < 700 then (if j = 699 then 0x803bcffcb15b2685622c3a1eabc95eb95e6 else 0) else (if j = 700 then 0x8038bffc606aa844c648341d9b9d62b9e14 else 0)) else (if j < 702 then (if j = 701 then 0x80361ffcad65a5f5122042de3b0965b8df7 else 0) else (if j = 702 then 0x803b0ffce26125346634389ebb717cb9de3 else 0)))) else (if j < 707 then (if j < 705 then (if j < 704 then (if j = 703 then 0x8038dffcb9586615722e389f2b5169bc5f1 else 0) else (if j = 704 then 0x80360ffcad64a6c4763d3a9e0b1171bc203 else 0)) else (if j < 706 then (if j = 705 then 0x8035dffc985de5353657389e6b5560b8611 else 0) else (if j = 706 then 0x80306ffca1632534de4d415dbacd5cb921f else 0))) else (if j < 709 then (if j < 708 then (if j = 707 then 0x800014dd21a42609067d36d2aaa5f9a32c9 else 0) else (if j = 708 then 0x8000150cfea6e3b9968c36116a8620a66b2 else 0)) else (if j < 720 then (if j = 709 then 0x80001474eaaae5896aa22f90aabe0caa6cf else 0) else (if j = 720 then 0x803c833567c49c567b53426066d91c89bff else 0)))))) else (if j < 738 then (if j < 730 then (if j < 726 then (if j < 724 then (if j < 722 then (if j = 721 then 0x803984415db9db06835940a1370912873ff else 0) else (if j = 722 then 0x803b7369a9b5dad6b3484361b70d1680fff else 0)) else (if j < 725 then (if j = 724 then 0x803e921d94c89cd6974d42a0c6ed088c3ff else 0) else (if j = 725 then 0x803c0191c8bf1c47234744a2a71cfb827ff else 0))) else (if j < 728 then (if j < 727 then (if j = 726 then 0x803e50e5eabe9cd7673646233709017ebff else 0) else (if j = 727 then 0x803a92460ba51be7473c44e44770e37bbff else 0)) else (if j < 729 then (if j = 728 then 0x803b62c5d8b65907373b43635725037e3ff else 0) else (if j = 729 then 0x803d01b221ae1a179b2e46a4b734fc763ff else 0)))) else (if j < 734 then (if j < 732 then (if j < 731 then (if j = 730 then 0x8039845a1e8adb46c73840a457d4c380fff else 0) else (if j = 731 then 0x803b0362b56a5b77ab2444e778209f747ff else 0)) else (if j < 733 then (if j = 732 then 0x803eb15210b85ac72f3f46638728f97d3ff else 0) else (if j = 733 then 0x803d419a48a51a377b364824f750f3743ff else 0))) else (if j < 736 then (if j < 735 then (if j = 734 then 0x803e202675a79b17db374b26b744dc70bff else 0) else (if j = 735 then 0x803e212283a41787fb2a49a70760dc6f3ff else 0)) else (if j < 737 then (if j = 736 then 0x803c71deb48599d7cb2a49a787b0bf6efff else 0) else (if j = 737 then 0x803f408e65b118b7fb2648e6b734df737ff else 0))))) else (if j < 746 then (if j < 742 then (if j < 740 then (if j < 739 then (if j = 738 then 0x803f4006cd96d96853274f699744d8643f6 else 0) else (if j = 739 then 0x803c011a8b9c9948132048a7e784c76f7ff else 0)) else (if j < 741 then (if j = 740 then 0x803f100f1b7f59985b31516b877ca8607ff else 0) else (if j = 741 then 0x803ff8deea7a26a3dd9b3fa648d978d05a4 else 0))) else (if j < 744 then (if j < 743 then (if j = 742 then 0x803ff8c6d76625745df63926b9516ecd1af else 0) else (if j = 743 then 0x803ff912fd7f24a415793e6798d56ecd9ab else 0)) else (if j < 745 then (if j = 744 then 0x803ff97eda71a622f5e73f2568b19ed2592 else 0) else (if j = 745 then 0x80324ffcd05524955242405ebad567baa02 else 0)))) else (if j < 750 then (if j < 748 then (if j < 747 then (if j = 746 then 0x80319ffd21466495622643df6abd67bd9e9 else 0) else (if j = 747 then 0x802d9ffce24c63e59e4a461e6ac54fb8618 else 0)) else (if j < 749 then (if j = 748 then 0x802d2ffcea4be5b5124a469deab156bc20f else 0) else (if j = 749 then 0x802dfffd6034a415c21f4c1f9ab159bb1e4 else 0))) else (if j < 758 then (if j < 751 then (if j = 750 then 0x802d6ffd8b2065660e1a4a1fbb053ebf5e2 else 0) else (if j = 751 then 0x802caffdc019a605ce09539feafd3aba9d1 else 0)) else (if j < 759 then (if j = 758 then 0x803ff912f06f24043dc53b27492578cd59f else 0) else (if j < 762 then (if j = 759 then 0x803ff88f166be2c529a64e29c881aab9176 else 0) else (if j = 762 then 0x803ff6d76266a05821475ceeb851999b97c else 0))))))))

private theorem pass000 :
    segment (fun k => checkPair 632 oHint uHint (632+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 632 oHint uHint (632+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 632 oHint uHint (632+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 632 oHint uHint (632+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 632 oHint uHint (632+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 632 oHint uHint (632+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 632 oHint uHint (632+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 632 oHint uHint (632+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 632 oHint uHint (632+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 632 oHint uHint (632+k)) 144 7 := by
  decide +kernel


theorem checked : Rows 632 633 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 (append_segment pass048 pass064))) (append_segment (append_segment pass080 pass096) (append_segment pass112 (append_segment pass128 pass144))))

end Row632

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
