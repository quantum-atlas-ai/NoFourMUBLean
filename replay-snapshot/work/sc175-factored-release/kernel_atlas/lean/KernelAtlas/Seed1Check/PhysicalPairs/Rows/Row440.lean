import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row440

private def oHint (_ : Nat) : Nat := 0

private def uHint (j : Nat) : Nat := (if j < 662 then (if j < 544 then (if j < 533 then (if j < 502 then (if j < 498 then (if j = 494 then 0x800018695c7c26b7ea325998b9062c93a55 else 0) else (if j < 500 then (if j = 498 then 0x800018755f76a7983a2259d859361f96e50 else 0) else (if j = 500 then 0x800018313d7c67d84237579659623994e5b else 0))) else (if j < 531 then (if j = 502 then 0x800018897b7665c7e2356058a8aa1d9565a else 0) else (if j < 532 then (if j = 531 then 0x803ff4b237879bfdc94d1fd8490997eb275 else 0) else (if j = 532 then 0x803ff519ca8ade0d41941cdac97185e5669 else 0)))) else (if j < 536 then (if j < 534 then (if j = 533 then 0x803ff469f4881d6da1931f5919398fe9e6c else 0) else (if j < 535 then (if j = 534 then 0x803ff5a61480594d898b2019492da4e825b else 0) else (if j = 535 then 0x803ff64e068bd82d296b1d58e959a1e6a6c else 0))) else (if j < 539 then (if j < 537 then (if j = 536 then 0x803ff56ddf9a19ecd98a435ef861cfc91f9 else 0) else (if j = 537 then 0x800019c6169bd4a48e9e8524e9c12060e8a else 0)) else (if j < 540 then (if j = 539 then 0x80001991f5a2d7147a8e8165b9a52463287 else 0) else (if j = 540 then 0x800019ba08a01614429a8325e9ad1762e88 else 0))))) else (if j < 653 then (if j < 580 then (if j < 546 then (if j = 544 then 0x803ff519a18e5f3d1da52bde592d96d4637 else 0) else (if j < 551 then (if j = 546 then 0x803ff5f1ec8b9b4d256d1c1ae97593e166a else 0) else (if j = 551 then 0x803ff759d686d5ccd5a8235bb95db4db63f else 0))) else (if j < 609 then (if j < 587 then (if j = 580 then 0x803ef5edb67e801deb542f2a17ae93b4555 else 0) else (if j = 587 then 0x801b757e5898529ffcbb5753c8edc0a82cb else 0)) else (if j < 652 then (if j = 609 then 0x803ff9c46076665d7198716cf8064944215 else 0) else (if j = 652 then 0x803ff479ac85405f7f3627aa077a87bed64 else 0)))) else (if j < 657 then (if j < 655 then (if j = 653 then 0x80367651b58d801dc7093c2777328eaa595 else 0) else (if j < 656 then (if j = 655 then 0x8034772d9791001bf758442926fa9f9d58b else 0) else (if j = 656 then 0x80330655aa94001d6312456756ee8fa29a1 else 0))) else (if j < 660 then (if j < 659 then (if j = 657 then 0x803106c19d94001d131945e7a6b294a01ae else 0) else (if j = 659 then 0x800019411786d56afe6a9f0f69c8f2aae7d else 0)) else (if j < 661 then (if j = 660 then 0x8000192d3f83d6eabe4b9ad119a10ba7673 else 0) else (if j = 661 then 0x800019251e8915da8e779c90f9b0f1a8a7e else 0)))))) else (if j < 748 then (if j < 669 then (if j < 665 then (if j < 663 then (if j = 662 then 0x800019110d83154b0a8ea2cfa99cf9a7a7c else 0) else (if j < 664 then (if j = 663 then 0x800019251886d37a9ea8a3102968eda9286 else 0) else (if j = 664 then 0x8000191d208395cae278a050699cfda7279 else 0))) else (if j < 666 then (if j = 665 then 0x800018d92882d7bb2a539dcfe9c512a726a else 0) else (if j < 668 then (if j = 666 then 0x800018e13c83d4aab688a190396d0ca6a74 else 0) else (if j = 668 then 0x800018e94485575ac6479e1159991ba4a5f else 0)))) else (if j < 743 then (if j < 741 then (if j = 669 then 0x800018e9238954aa42a7a1917970f3a627c else 0) else (if j < 742 then (if j = 741 then 0x803ff699e49c25c1fb2a6fe6056d29a5ac7 else 0) else (if j = 742 then 0x803ff781c39623016f786a25557d1babed8 else 0))) else (if j < 746 then (if j < 744 then (if j = 743 then 0x803ff6addf97e5426f286d65955931a76d0 else 0) else (if j = 744 then 0x803ff745de8de4117b7a6b24f58928a7adc else 0)) else (if j < 747 then (if j = 746 then 0x80105e9401742366de9e548cc899bdbdf08 else 0) else (if j = 747 then 0x80166f640174a216a68a60d0a8c1d2ab2c7 else 0))))) else (if j < 755 then (if j < 751 then (if j < 749 then (if j = 748 then 0x80164f88017163561e9c5c907891d9b06c9 else 0) else (if j < 750 then (if j = 749 then 0x800fcffc075764a6bea5620e2799f2b8adc else 0) else (if j = 750 then 0x80093ffc223427e76eb6678ce66619c16db else 0))) else (if j < 753 then (if j < 752 then (if j = 751 then 0x800ddffc6937a6a71e8972d1a65e2ab0e96 else 0) else (if j = 752 then 0x803ff66a06a4650226f57267d56920a4aae else 0)) else (if j < 754 then (if j = 753 then 0x803ff5de1da76692eaad7668a56926a0a9d else 0) else (if j = 754 then 0x803ff5564aa825a31aa37ba9b5552a9c688 else 0)))) else (if j < 758 then (if j < 756 then (if j = 755 then 0x803ff6e5f2a0a1d29b0e70a755412ba62b5 else 0) else (if j < 757 then (if j = 756 then 0x803ff6423da0a3f232e773a8d57122a329d else 0) else (if j = 757 then 0x803ff5ea139ce5b2daf074a6a54535a32b4 else 0))) else (if j < 760 then (if j < 759 then (if j = 758 then 0x803ff71ddc94a301f75d6ee5354935a72d0 else 0) else (if j = 759 then 0x803ff6b2169523724b217867e519419eea0 else 0)) else (if j < 761 then (if j = 760 then 0x803ff5fa44aa6472fa92762a5581189fe8d else 0) else (if j = 761 then 0x803ff55649a1e723728e79a8e5692c9ea8f else 0)))))))

private theorem pass000 :
    segment (fun k => checkPair 440 oHint uHint (440+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 440 oHint uHint (440+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 440 oHint uHint (440+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 440 oHint uHint (440+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 440 oHint uHint (440+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 440 oHint uHint (440+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 440 oHint uHint (440+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 440 oHint uHint (440+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 440 oHint uHint (440+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 440 oHint uHint (440+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 440 oHint uHint (440+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 440 oHint uHint (440+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 440 oHint uHint (440+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 440 oHint uHint (440+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 440 oHint uHint (440+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 440 oHint uHint (440+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 440 oHint uHint (440+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 440 oHint uHint (440+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 440 oHint uHint (440+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 440 oHint uHint (440+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 440 oHint uHint (440+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 440 oHint uHint (440+k)) 336 7 := by
  decide +kernel


theorem checked : Rows 440 441 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 (append_segment pass048 pass064))) (append_segment (append_segment pass080 (append_segment pass096 pass112)) (append_segment pass128 (append_segment pass144 pass160)))) (append_segment (append_segment (append_segment pass176 pass192) (append_segment pass208 (append_segment pass224 pass240))) (append_segment (append_segment pass256 (append_segment pass272 pass288)) (append_segment pass304 (append_segment pass320 pass336)))))

end Row440

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
