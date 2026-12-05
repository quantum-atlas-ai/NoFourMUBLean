import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row397

private def oHint (j : Nat) : Nat := (if j < 641 then (if j < 638 then (if j < 637 then (if j = 636 then 0xb9d78d3dae91e26abc017c86fa4ed28edf8 else 0) else (if j = 637 then 0xb5524e75868b5b0c70019704798e93a71c3 else 0)) else (if j < 639 then (if j = 638 then 0xb39bfb95f895e7a9a0016f4b79eaea8161d else 0) else (if j < 640 then (if j = 639 then 0xb75b5bc9e495a8299c016cca5a36f38121e else 0) else (if j = 640 then 0xb497dd11bc949fab30018288c97ec5941ef else 0)))) else (if j < 644 then (if j < 642 then (if j = 641 then 0xbc14ae396d93de7ba0018644ea0ab39f1df else 0) else (if j < 643 then (if j = 642 then 0xc992cf7d4199d9bc04018e007a9ee29f1b1 else 0) else (if j = 643 then 0xbd8e5ffd2a8cd51d4023a48129627fbc18a else 0))) else (if j < 645 then (if j = 644 then 0xc04e9ffd228f50ed0077ab8199ae8fb5160 else 0) else (if j < 708 then (if j = 645 then 0xbd18ed09c197a24a600179074a46fc875f7 else 0) else (if j = 708 then 0xbace1ffd3684cfad348fb142c9125cc5152 else 0)))))

private def uHint (j : Nat) : Nat := (if j < 725 then (if j < 463 then (if j < 454 then (if j < 441 then (if j < 400 then (if j = 399 then 0x80001b4a5a4c6379391991e2a32eb9aed53 else 0) else (if j < 401 then (if j = 400 then 0x80001b426748e5b8fd079222a312c7af14a else 0) else (if j = 401 then 0x80001b9a9034a5499cf891a2b2c6acb994e else 0))) else (if j < 450 then (if j = 441 then 0x800018ba6a57aa2cf02b9ce7a4f2f87bcf2 else 0) else (if j < 452 then (if j = 450 then 0x800019465c56285b18af9da79526cb808fc else 0) else (if j = 452 then 0x8000199e5754a7caacc9a0676516cd7f8f9 else 0)))) else (if j < 460 then (if j < 458 then (if j = 454 then 0x800019a25e5aa4a92d3b9ba7956e9784d16 else 0) else (if j < 459 then (if j = 458 then 0x800017264a916418b934822a78aa6a62135 else 0) else (if j = 459 then 0x8000166e719662e8ed2d7e6ba8aa6068d20 else 0))) else (if j < 461 then (if j = 460 then 0x80001582698e23e999567cac38be646b50b else 0) else (if j < 462 then (if j = 461 then 0x800016ba4e97e3491d277feaa8e66166124 else 0) else (if j = 462 then 0x800016926a89a3088d747fea7886686992b else 0))))) else (if j < 486 then (if j < 471 then (if j < 464 then (if j = 463 then 0x800016c26992614885647fe9d8b6556d12e else 0) else (if j < 465 then (if j = 464 then 0x800015d25e8ae4b97d547debf8a67366514 else 0) else (if j = 465 then 0x800016365388235919807f2a68a6686ad22 else 0))) else (if j < 474 then (if j = 471 then 0x800018325a8d9a2859ac885f2841f07f5ef else 0) else (if j < 481 then (if j = 474 then 0x8000188240939aa8a181861e985a107a5ee else 0) else (if j = 481 then 0x80001b11ee74df68496e8d60e44acaa5153 else 0)))) else (if j < 670 then (if j < 508 then (if j = 486 then 0x80001b45fc6c5d68cd748b60047ab2aad5e else 0) else (if j < 509 then (if j = 508 then 0x800016aa558ea269215580aaf89e5c69128 else 0) else (if j = 509 then 0x8000162a3e842419b5767fab48926e6751e else 0))) else (if j < 720 then (if j = 670 then 0x803ffa4add851394523345f0315296a965a else 0) else (if j < 724 then (if j = 720 then 0x80001de8738666e6020f8058876e749e9b2 else 0) else (if j = 724 then 0x80001c0cbd97e6661df680d7478a709e1c4 else 0)))))) else (if j < 752 then (if j < 733 then (if j < 728 then (if j < 726 then (if j = 725 then 0x80001c80989a283605de7f1727e6749b1be else 0) else (if j < 727 then (if j = 726 then 0x80001b54bb91e67731f77d17a79a5d9f1d7 else 0) else (if j = 727 then 0x80001e707a7c68b5f1f77c1937ee7098db6 else 0))) else (if j < 729 then (if j = 728 then 0x80001dac8a8726f5fa057d5907ae749cdaf else 0) else (if j < 732 then (if j = 729 then 0x80001c74b680e55706167a1947965a9edce else 0) else (if j = 732 then 0x80001ba1009023c632127b98c7a25e9b9d5 else 0)))) else (if j < 741 then (if j < 736 then (if j = 733 then 0x80001ce8e77b23c63e2c789a67aa599adcf else 0) else (if j < 739 then (if j = 736 then 0x80001d80e9776585b61a77dad7ea6496dc1 else 0) else (if j = 739 then 0x80001b7cc197e756e5d47a57e80a679adca else 0))) else (if j < 743 then (if j = 741 then 0x800017e24891de2755c18b6636b263675c5 else 0) else (if j < 744 then (if j = 743 then 0x8000183a5d8e9dc799998de566a659689d0 else 0) else (if j = 744 then 0x8000184a528cdca6d9e98da746ce5561dc8 else 0))))) else (if j < 758 then (if j < 755 then (if j < 753 then (if j = 752 then 0x800017ae558cde2801aa8825766a70699d7 else 0) else (if j < 754 then (if j = 753 then 0x800017c25e8d1fc8955c8923d64273715d7 else 0) else (if j = 754 then 0x80001772738c5c4835b08525e66a6068df1 else 0))) else (if j < 756 then (if j = 755 then 0x800017e66b86db8805c787e5a68a67635f1 else 0) else (if j < 757 then (if j = 756 then 0x800017c278845ac7f1de85e7166a5a629fa else 0) else (if j = 757 then 0x800017ea758edae78dc4896676be4c645e9 else 0)))) else (if j < 761 then (if j < 759 then (if j = 758 then 0x80001816648cd986ea118a27d7064d5b1e2 else 0) else (if j < 760 then (if j = 759 then 0x8000183a7588197729fa8a26e712395d1fa else 0) else (if j = 760 then 0x800017aa7383dea911678624060a7b6f9ed else 0))) else (if j < 762 then (if j = 761 then 0x800017ea81899d689d6488248642596f5f1 else 0) else (if j < 779 then (if j = 762 then 0x800017d67e849b9881a484e3d6ca4968613 else 0) else (if j = 779 then 0x800017b6a0879707adf88d298725fd58e0a else 0)))))))

private theorem pass000 :
    segment (fun k => checkPair 397 oHint uHint (397+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 397 oHint uHint (397+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 397 oHint uHint (397+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 397 oHint uHint (397+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 397 oHint uHint (397+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 397 oHint uHint (397+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 397 oHint uHint (397+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 397 oHint uHint (397+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 397 oHint uHint (397+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 397 oHint uHint (397+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 397 oHint uHint (397+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 397 oHint uHint (397+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 397 oHint uHint (397+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 397 oHint uHint (397+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 397 oHint uHint (397+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 397 oHint uHint (397+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 397 oHint uHint (397+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 397 oHint uHint (397+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 397 oHint uHint (397+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 397 oHint uHint (397+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 397 oHint uHint (397+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 397 oHint uHint (397+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 397 oHint uHint (397+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 397 oHint uHint (397+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 397 oHint uHint (397+k)) 384 2 := by
  decide +kernel


theorem checked : Rows 397 398 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment pass048 (append_segment pass064 pass080))) (append_segment (append_segment pass096 (append_segment pass112 pass128)) (append_segment pass144 (append_segment pass160 pass176)))) (append_segment (append_segment (append_segment pass192 (append_segment pass208 pass224)) (append_segment pass240 (append_segment pass256 pass272))) (append_segment (append_segment pass288 (append_segment pass304 pass320)) (append_segment (append_segment pass336 pass352) (append_segment pass368 pass384)))))

end Row397

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
