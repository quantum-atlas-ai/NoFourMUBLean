import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row395

private def oHint (j : Nat) : Nat := (if j < 642 then (if j < 638 then (if j < 636 then (if j < 500 then (if j = 492 then 0x3e5e2d3cf2007807ba53e40f4b707162a94 else 0) else (if j = 500 then 0x3a5b7d4cb60079772697e6ce4bc84f62ea3 else 0)) else (if j < 637 then (if j = 636 then 0xbcd8dcc5b99ae489f4016bc35b532382616 else 0) else (if j = 637 then 0xba55ed9199999f8b08017b017b02f7921f5 else 0))) else (if j < 640 then (if j < 639 then (if j = 638 then 0xb4dbeb69fb9be7d94c0166c86a87277b227 else 0) else (if j = 639 then 0xb91b6b8de69ca889400162c72ad73779e2a else 0)) else (if j < 641 then (if j = 640 then 0xb7d97c85c89ea1fa5c0170859a871786a0b else 0) else (if j = 641 then 0xbfd6fd71829de1ea98016fc15b4b128de09 else 0)))) else (if j < 707 then (if j < 644 then (if j < 643 then (if j = 642 then 0xc4567de56ea05e3a703875801b9b238b5eb else 0) else (if j = 643 then 0xbe541e4d549b5b7b543e81801af6e69edd2 else 0)) else (if j < 645 then (if j = 644 then 0xc093ee6d4d9cd7db188488c01b2aec9b5af else 0) else (if j = 645 then 0xbf99acadcaa063b9b0016a439b2f4a7ca0f else 0))) else (if j < 709 then (if j < 708 then (if j = 707 then 0xbf167de18695606ac01377001b8ef3925fb else 0) else (if j = 708 then 0xbe538eb15194d66b88878ec01abec1abd9b else 0)) else (if j < 710 then (if j = 709 then 0xc1556e514398dc5ae0637c001b6edc9cddc else 0) else (if j = 710 then 0xbd517c49418bd9e9a98b97c01ae68eb2d89 else 0)))))

private def uHint (j : Nat) : Nat := (if j < 752 then (if j < 547 then (if j < 481 then (if j < 400 then (if j = 399 then 0x80001af25e55e1a8dd3b8a9cb65e3f9f5ba else 0) else (if j < 401 then (if j = 400 then 0x80001ab6694ee5d8952a8a5cb6324ca05b3 else 0) else (if j = 401 then 0x80001b4e953424b9991588dc660236a91bd else 0))) else (if j < 486 then (if j = 481 then 0x80001ab5cd835ce805a7891be7164f989ac else 0) else (if j < 543 then (if j = 486 then 0x80001b05d47859f8e1b0871b96fe459f1af else 0) else (if j = 543 then 0x800015fadf8799097d926213ba917389703 else 0)))) else (if j < 553 then (if j < 549 then (if j = 547 then 0x8000160714985748a56a5d134af17885f0d else 0) else (if j < 550 then (if j = 549 then 0x80001506ffa39a1855775a93fb057987301 else 0) else (if j = 550 then 0x8000153b2e941329899b5f920ad16d8bf14 else 0))) else (if j < 603 then (if j = 553 then 0x8000171ea5929448d5cc6352aa79818d2f6 else 0) else (if j < 670 then (if j = 603 then 0x8035fb10ee549a26d3995c55d82d377b3ff else 0) else (if j = 670 then 0x803ffb1b258b5401d23533ae243a3694ab7 else 0))))) else (if j < 762 then (if j < 757 then (if j < 754 then (if j = 752 then 0x800017d24e905bd7f1c487e4886a115860b else 0) else (if j < 756 then (if j = 754 then 0x8000175a8592592865b48464f87e0155627 else 0) else (if j = 756 then 0x800017c28383d7e815fd8566287df84fe2f else 0))) else (if j < 759 then (if j = 757 then 0x8000183a8398570765c688e588c9ec50625 else 0) else (if j < 761 then (if j = 759 then 0x800018967c8c55b6ee178a678879ee4d61e else 0) else (if j = 761 then 0x8000181a9f919a18cd4387638869f95ae29 else 0)))) else (if j < 780 then (if j < 767 then (if j = 762 then 0x800017c29d8817592198842537f60d59a29 else 0) else (if j < 779 then (if j = 767 then 0x8000176e60895987f60a8ce559a17d53640 else 0) else (if j = 779 then 0x800016ca918d557905f08b25fa256e4e63f else 0))) else (if j < 781 then (if j = 780 then 0x800017ce45911a46c22f8d64c9758555247 else 0) else (if j < 782 then (if j = 781 then 0x80001826568ad6e79a228ee4e9a18f4ee43 else 0) else (if j = 782 then 0x800018124395d9871a048ea479a18f5323b else 0))))))

private theorem pass000 :
    segment (fun k => checkPair 395 oHint uHint (395+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 395 oHint uHint (395+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 395 oHint uHint (395+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 395 oHint uHint (395+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 395 oHint uHint (395+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 395 oHint uHint (395+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 395 oHint uHint (395+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 395 oHint uHint (395+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 395 oHint uHint (395+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 395 oHint uHint (395+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 395 oHint uHint (395+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 395 oHint uHint (395+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 395 oHint uHint (395+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 395 oHint uHint (395+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 395 oHint uHint (395+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 395 oHint uHint (395+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 395 oHint uHint (395+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 395 oHint uHint (395+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 395 oHint uHint (395+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 395 oHint uHint (395+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 395 oHint uHint (395+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 395 oHint uHint (395+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 395 oHint uHint (395+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 395 oHint uHint (395+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 395 oHint uHint (395+k)) 384 4 := by
  decide +kernel


theorem checked : Rows 395 396 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment pass048 (append_segment pass064 pass080))) (append_segment (append_segment pass096 (append_segment pass112 pass128)) (append_segment pass144 (append_segment pass160 pass176)))) (append_segment (append_segment (append_segment pass192 (append_segment pass208 pass224)) (append_segment pass240 (append_segment pass256 pass272))) (append_segment (append_segment pass288 (append_segment pass304 pass320)) (append_segment (append_segment pass336 pass352) (append_segment pass368 pass384)))))

end Row395

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
