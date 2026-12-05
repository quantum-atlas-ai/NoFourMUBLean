import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row631

private def oHint (_ : Nat) : Nat := 0

private def uHint (j : Nat) : Nat := (if j < 742 then (if j < 724 then (if j < 654 then (if j < 651 then (if j < 649 then (if j = 646 then 0x800015c230633489094f84e0b3f9e4aca4d else 0) else (if j = 649 then 0x800013da835e300c110f7bdec3fdd6c1e47 else 0)) else (if j < 652 then (if j = 651 then 0x800015e6476871c7e19086e17475e3a463f else 0) else (if j < 653 then (if j = 652 then 0x800015ae535ef27771ca89216461eea0a3f else 0) else (if j = 653 then 0x800015a2595d70d88d9d8b60f411eaa5e40 else 0)))) else (if j < 657 then (if j < 655 then (if j = 654 then 0x800014da6769ef89f94a83a01455dab2e38 else 0) else (if j < 656 then (if j = 655 then 0x800013f68a646c3be52f825f040dd0bd63e else 0) else (if j = 656 then 0x800014827c676a79c5b28ce02445d9af227 else 0))) else (if j < 720 then (if j = 657 then 0x800014f6656e28ab5d4787df5455c5b7e34 else 0) else (if j < 722 then (if j = 720 then 0x803ff10157d9db46bb928920325e025afe8 else 0) else (if j = 722 then 0x803ff0adaccf9936fb8d87e1c289f8513f8 else 0))))) else (if j < 734 then (if j < 729 then (if j < 725 then (if j = 724 then 0x803ff0598ed59c3703738ee0b28a045bbba else 0) else (if j < 726 then (if j = 725 then 0x803ba005d2ca9b87a75790e2a2f20353b97 else 0) else (if j = 726 then 0x803bd005f3c45c77df309162e346095277c else 0))) else (if j < 732 then (if j = 729 then 0x803cb00631bc19580f398fa4a341fb4839e else 0) else (if j < 733 then (if j = 732 then 0x803de0061abf9a77b3468ee36351ef51399 else 0) else (if j = 733 then 0x803c70065ab219a7ff388d64c399e749f9a else 0)))) else (if j < 738 then (if j < 735 then (if j = 734 then 0x803940066eab9b384f139065b405e34c75c else 0) else (if j < 737 then (if j = 735 then 0x803c50068dab576883249066d3b9d744f89 else 0) else (if j = 737 then 0x803bc00664b358e8731792a633a5e84936f else 0))) else (if j < 740 then (if j = 738 then 0x803a1006b79d99d8a3038fe81449d44375a else 0) else (if j < 741 then (if j = 740 then 0x8039a006f68b99d8bb088f69a481af41b5f else 0) else (if j = 741 then 0x803ff7bb1683633451a78eaa853a12a3532 else 0)))))) else (if j < 761 then (if j < 755 then (if j < 752 then (if j < 743 then (if j = 742 then 0x803ff7930d72e204d5ef8beae59e0a9f137 else 0) else (if j < 744 then (if j = 743 then 0x803ff7f7248861445d918c2bb53e07a0d40 else 0) else (if j = 744 then 0x803ff86eff7ba2a355f8816955ba0aac13f else 0))) else (if j < 753 then (if j = 752 then 0x803ff69f3c7ae205fd92982d7542089112f else 0) else (if j < 754 then (if j = 753 then 0x803ff68f558521d62d4c9aeeb505fc8cd3c else 0) else (if j = 754 then 0x803ff5df667be0975556a06fe51a138251f else 0)))) else (if j < 758 then (if j < 756 then (if j = 755 then 0x803ff69b56735ef6d194986f35620e87d29 else 0) else (if j < 757 then (if j = 756 then 0x803ff623596e603739969befa572138291e else 0) else (if j = 757 then 0x803ff7234d84a055e15b982de5061e90d22 else 0))) else (if j < 759 then (if j = 758 then 0x803ff7d72179e0f4f1b78e2b5562289e91c else 0) else (if j < 760 then (if j = 759 then 0x803ff76f37789fe595a986adb60e0595d2c else 0) else (if j = 760 then 0x803ff5bf707360978d699ef0f545f57d939 else 0))))) else (if j < 767 then (if j < 764 then (if j < 762 then (if j = 761 then 0x803ff67f7084a056d9259d7065060483935 else 0) else (if j < 763 then (if j = 762 then 0x803ff5df79761e17e55f8fb24625e57d539 else 0) else (if j = 763 then 0x80001eb63904a2d75201b81c54d5a29be1a else 0))) else (if j < 765 then (if j = 764 then 0x80082e7a460062c76e10af9d9581909ba10 else 0) else (if j < 766 then (if j = 765 then 0x80090efe1f006506da17ad5be5f9949fe03 else 0) else (if j = 766 then 0x80001a79154625d94a84ad91d356919826f else 0)))) else (if j < 780 then (if j < 778 then (if j = 767 then 0x80001a51184de7a8b277ad51c37a909ba5b else 0) else (if j < 779 then (if j = 778 then 0x80001a8104476748ea91ae10d34a9e9a669 else 0) else (if j = 779 then 0x80001a25375325d8ea5caad363c6789825c else 0))) else (if j < 781 then (if j = 780 then 0x80001a450751e868727dac91a36e909ce5c else 0) else (if j < 782 then (if j = 781 then 0x80001a8cf74c66a90a88af51933e879ca68 else 0) else (if j = 782 then 0x80001a5cfa54e7c8a676add2535e7e9ee5c else 0)))))))

private theorem pass000 :
    segment (fun k => checkPair 631 oHint uHint (631+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 631 oHint uHint (631+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 631 oHint uHint (631+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 631 oHint uHint (631+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 631 oHint uHint (631+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 631 oHint uHint (631+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 631 oHint uHint (631+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 631 oHint uHint (631+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 631 oHint uHint (631+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 631 oHint uHint (631+k)) 144 8 := by
  decide +kernel


theorem checked : Rows 631 632 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 (append_segment pass048 pass064))) (append_segment (append_segment pass080 pass096) (append_segment pass112 (append_segment pass128 pass144))))

end Row631

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
