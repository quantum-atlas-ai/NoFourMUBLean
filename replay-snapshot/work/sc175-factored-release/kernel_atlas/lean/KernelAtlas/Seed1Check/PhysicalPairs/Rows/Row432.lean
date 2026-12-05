import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row432

private def oHint (_ : Nat) : Nat := 0

private def uHint (j : Nat) : Nat := (if j < 605 then (if j < 494 then (if j < 488 then (if j < 452 then (if j = 449 then 0x803ddfe14568a4024a4dffdff389c585d4b else 0) else (if j < 487 then (if j = 452 then 0x803e1f69425becc4a57cffddd419b488557 else 0) else (if j = 487 then 0x800019159b8ea27749f17120170656951d6 else 0))) else (if j < 491 then (if j < 489 then (if j = 488 then 0x80001995fb7720c721f47ce0868e4796dc8 else 0) else (if j = 489 then 0x80001a459c76a2d7d1dc7760071238971d3 else 0)) else (if j < 493 then (if j = 491 then 0x800019ad8c7926f785d875de37664c955d4 else 0) else (if j = 493 then 0x80001981e366a167fa137c5f06c2339a1db else 0)))) else (if j < 575 then (if j < 499 then (if j < 495 then (if j = 494 then 0x8000192d637ee677362471dde76e49949eb else 0) else (if j = 495 then 0x8000182595852627461d711d97425e959e5 else 0)) else (if j < 537 then (if j = 499 then 0x80001889627ce4d8562a6f9d77664098df6 else 0) else (if j = 537 then 0x80001ade1f95d1c4929597a009c52566674 else 0))) else (if j < 577 then (if j < 576 then (if j = 575 then 0x803ff581d471cd1b974f5730e6d66eb30ad else 0) else (if j = 576 then 0x803ff589d37e0ceb4b3359ef471281aa8bb else 0)) else (if j < 603 then (if j = 577 then 0x803ff62da76e077c837d562e87427ab04b8 else 0) else (if j = 603 then 0x800017f60c51a417868b58e156c6298e276 else 0))))) else (if j < 629 then (if j < 622 then (if j < 620 then (if j < 618 then (if j = 605 then 0x8000185a115d26763a695b62865a488b662 else 0) else (if j = 618 then 0x803ffb44668cdfdc9d7085b4c6c69d3b96b else 0)) else (if j < 621 then (if j = 620 then 0x8037e7e636f00e57356e8811fffd11731e0 else 0) else (if j = 621 then 0x8037c86e27ebd226f53e8851cffd0d729e8 else 0))) else (if j < 626 then (if j < 624 then (if j = 622 then 0x8036b77de6ec93b8613f8a51effd14701e2 else 0) else (if j = 624 then 0x8036b79a01f04e089d5c85d29ffd226e9e1 else 0)) else (if j < 627 then (if j = 626 then 0x803807cdeeed1028396589122ffd14721dc else 0) else (if j = 627 then 0x80377789ebf40e595d2f86924ffd246d9e8 else 0)))) else (if j < 670 then (if j < 658 then (if j < 647 then (if j = 629 then 0x803696fdb1f21039fd4b87d2affd296c5dd else 0) else (if j = 647 then 0x803ff5998b7d8b8c275759ad579a81a78c2 else 0)) else (if j < 667 then (if j = 658 then 0x803ff5513783843d17db576e17269da14d6 else 0) else (if j = 667 then 0x800019999877976a022cb5961849479e1fb else 0))) else (if j < 762 then (if j < 714 then (if j = 670 then 0x800019cd7f8e55d7e280b55898394490a11 else 0) else (if j = 714 then 0x80079ffe040ca6b7a584842ce5063a92d5a else 0)) else (if j < 779 then (if j = 762 then 0x803ff3eae29b5fc6f602a170d3bd7990dcd else 0) else (if j = 779 then 0x8036a727bf76956998e27d3ff5b5d96792c else 0))))))

private theorem pass000 :
    segment (fun k => checkPair 432 oHint uHint (432+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 432 oHint uHint (432+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 432 oHint uHint (432+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 432 oHint uHint (432+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 432 oHint uHint (432+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 432 oHint uHint (432+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 432 oHint uHint (432+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 432 oHint uHint (432+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 432 oHint uHint (432+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 432 oHint uHint (432+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 432 oHint uHint (432+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 432 oHint uHint (432+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 432 oHint uHint (432+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 432 oHint uHint (432+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 432 oHint uHint (432+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 432 oHint uHint (432+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 432 oHint uHint (432+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 432 oHint uHint (432+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 432 oHint uHint (432+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 432 oHint uHint (432+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 432 oHint uHint (432+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 432 oHint uHint (432+k)) 336 15 := by
  decide +kernel


theorem checked : Rows 432 433 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 (append_segment pass048 pass064))) (append_segment (append_segment pass080 (append_segment pass096 pass112)) (append_segment pass128 (append_segment pass144 pass160)))) (append_segment (append_segment (append_segment pass176 pass192) (append_segment pass208 (append_segment pass224 pass240))) (append_segment (append_segment pass256 (append_segment pass272 pass288)) (append_segment pass304 (append_segment pass320 pass336)))))

end Row432

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
