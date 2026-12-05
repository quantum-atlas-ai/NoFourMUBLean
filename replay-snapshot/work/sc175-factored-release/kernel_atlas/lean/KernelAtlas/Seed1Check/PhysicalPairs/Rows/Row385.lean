import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row385

private def oHint (j : Nat) : Nat := (if j < 613 then (if j < 610 then (if j < 609 then (if j = 608 then 0x5b714a60786365fffd13e09ea780f4a1136 else 0) else (if j = 609 then 0x5b6f7a845b68647ffd2bdddf0739199b141 else 0)) else (if j < 611 then (if j = 610 then 0x5ab23acc9e68a2effceee71d17a0d9aad22 else 0) else (if j < 612 then (if j = 611 then 0x5a314ab08868a31ffd08e45cf75cffa6d2a else 0) else (if j = 612 then 0x56325b306568e4cffcefe55cf728f7ae11c else 0)))) else (if j < 616 then (if j < 614 then (if j = 613 then 0x55b34bec996f612ffca9ec9cc728c6b491a else 0) else (if j < 615 then (if j = 614 then 0x55324bbc9d731faffcb9ec5bb700e7b251d else 0) else (if j = 615 then 0x56f17b28b7745fcffcbeec5c4748eca752a else 0))) else (if j < 617 then (if j = 616 then 0x5730daf4846e241ffcd5e5de2705009f542 else 0) else (if j < 618 then (if j = 617 then 0x5670ba947f6c22dffd0ee89e0779039c128 else 0) else (if j = 618 then 0x4634ecf0a08a161fb8b6ffdca69cc0b84e9 else 0)))))

private def uHint (j : Nat) : Nat := (if j < 437 then (if j < 411 then (if j < 406 then (if j < 404 then (if j = 403 then 0x8000179663902735d98b7de448aa527816a else 0) else (if j < 405 then (if j = 404 then 0x80001832a291671581347aa4e89a557b563 else 0) else (if j = 405 then 0x800017fa7599a3a591867de488d24c7995d else 0))) else (if j < 408 then (if j < 407 then (if j = 406 then 0x800018ee9ea123a495407e6468da597a54d else 0) else (if j = 407 then 0x8000183a5ba1a5b4d58180a3a8f26274d54 else 0)) else (if j < 410 then (if j = 408 then 0x800018062ba3636501d5842369025b73153 else 0) else (if j = 410 then 0x800019268b92e355c9347ce488ba4c7ad62 else 0)))) else (if j < 427 then (if j < 413 then (if j = 411 then 0x8000192a3ea2a04531a1856388fe5374152 else 0) else (if j < 415 then (if j = 413 then 0x800018be28b11f5485d785e3294a5872d44 else 0) else (if j = 415 then 0x800018ce5b9ee49591487863d932487c161 else 0))) else (if j < 434 then (if j < 428 then (if j = 427 then 0x800019a974b417c5a25ea29d2532dc4066c else 0) else (if j = 428 then 0x800018f1aeb3d784e288a05db4eae140a77 else 0)) else (if j < 436 then (if j = 434 then 0x800019c540b99695de79a31ce52ee23da73 else 0) else (if j = 436 then 0x800019016bcdd47436b5a31d84bef73a27c else 0))))) else (if j < 741 then (if j < 453 then (if j < 438 then (if j = 437 then 0x800018f572c112e5fe8ea29cc532eb3e26a else 0) else (if j < 439 then (if j = 438 then 0x8000198115d55354faaea4dce4fefb37276 else 0) else (if j = 439 then 0x800018b14cc616350eb9a05dc4e6f239e81 else 0))) else (if j < 672 then (if j < 551 then (if j = 453 then 0x800017163662f12619e38b648512f43ea52 else 0) else (if j = 551 then 0x80361ffd1a8216252a2dd3e197e1f945d94 else 0)) else (if j < 710 then (if j = 672 then 0x803ff545fcbc94fa0600cae10546e15d919 else 0) else (if j = 710 then 0x803ff5b2d2af89066edc886bc3d6f16e97d else 0)))) else (if j < 745 then (if j < 743 then (if j = 741 then 0x80001991719b9a6776389f9f2971908bd6c else 0) else (if j < 744 then (if j = 743 then 0x80001a099e9a97a7f1fda39fd9219c88566 else 0) else (if j = 744 then 0x800019f97292d9770e6aa19f495d9289d6d else 0))) else (if j < 757 then (if j < 755 then (if j = 745 then 0x800a7ffc1c6a618602a89f9b85ba3e6c256 else 0) else (if j = 755 then 0x800019ada8909668da0ea19ff911a88d156 else 0)) else (if j < 758 then (if j = 757 then 0x8000199ddb9916a84ddba060b8f5b287562 else 0) else (if j = 758 then 0x800019f17f95d6c7b255a09f79719b8b15b else 0))))))

private theorem pass000 :
    segment (fun k => checkPair 385 oHint uHint (385+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 385 oHint uHint (385+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 385 oHint uHint (385+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 385 oHint uHint (385+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 385 oHint uHint (385+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 385 oHint uHint (385+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 385 oHint uHint (385+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 385 oHint uHint (385+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 385 oHint uHint (385+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 385 oHint uHint (385+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 385 oHint uHint (385+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 385 oHint uHint (385+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 385 oHint uHint (385+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 385 oHint uHint (385+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 385 oHint uHint (385+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 385 oHint uHint (385+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 385 oHint uHint (385+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 385 oHint uHint (385+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 385 oHint uHint (385+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 385 oHint uHint (385+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 385 oHint uHint (385+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 385 oHint uHint (385+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 385 oHint uHint (385+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 385 oHint uHint (385+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 385 oHint uHint (385+k)) 384 14 := by
  decide +kernel


theorem checked : Rows 385 386 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment pass048 (append_segment pass064 pass080))) (append_segment (append_segment pass096 (append_segment pass112 pass128)) (append_segment pass144 (append_segment pass160 pass176)))) (append_segment (append_segment (append_segment pass192 (append_segment pass208 pass224)) (append_segment pass240 (append_segment pass256 pass272))) (append_segment (append_segment pass288 (append_segment pass304 pass320)) (append_segment (append_segment pass336 pass352) (append_segment pass368 pass384)))))

end Row385

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
