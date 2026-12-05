import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row357

private def oHint (j : Nat) : Nat := (if j < 419 then (if j < 408 then (if j < 405 then (if j < 404 then (if j = 403 then 0xccd2415ecc367ff949a5337a169231741f0 else 0) else (if j = 404 then 0xcd5301a2c03c7ff8f59d303ae6a6226de13 else 0)) else (if j < 406 then (if j = 405 then 0xce54613ee13f3ff8e58e36bb765a426cde6 else 0) else (if j < 407 then (if j = 406 then 0xcc5551fad344bff8557c33fa966661699eb else 0) else (if j = 407 then 0xce937176da403ff8c98b32f9b62274731d5 else 0)))) else (if j < 416 then (if j < 409 then (if j = 408 then 0xce14016af03c3ff8d584373a06268f721a7 else 0) else (if j < 414 then (if j = 409 then 0xcdd5729abe327ff9317830b966de496d5f7 else 0) else (if j = 414 then 0xd41521aed839fff9517331fa264a54705f3 else 0))) else (if j < 417 then (if j = 416 then 0x2fe95b81216e137f5538c656e78542ffc56 else 0) else (if j < 418 then (if j = 417 then 0x37e7fb694b75116ec93cb816b79d6effc62 else 0) else (if j = 418 then 0x42251b1d4b7e0ffd01b7a897d7e579ffc71 else 0))))) else (if j < 587 then (if j < 584 then (if j < 511 then (if j = 419 then 0x3ca66b393179d3ee0958b119078167ffc66 else 0) else (if j < 512 then (if j = 511 then 0x823461b2e2cc053aa27e00744bed8fec081 else 0) else (if j = 512 then 0x92f42216eaba40a9574000787b0156ec8b3 else 0))) else (if j < 585 then (if j = 584 then 0x816d53ee4dc2801a7b06292d0a7612d0c9f else 0) else (if j < 586 then (if j = 585 then 0x6ff400da81e3468bc25c07afdc761deb001 else 0) else (if j = 586 then 0x847252b2a0cb401a46eb08b2cb59c9eac6b else 0)))) else (if j < 592 then (if j < 588 then (if j = 587 then 0x8b2be59e27aec0172fe12aee49b20cd78a0 else 0) else (if j < 589 then (if j = 588 then 0x92f133769db4c018738b0eb51a758ae68b8 else 0) else (if j = 589 then 0x64f6700a9cecd2fcd146006eddc5f0dec35 else 0))) else (if j < 593 then (if j = 592 then 0x7573a2026fd64b185ae90271cc39f6f6401 else 0) else (if j < 724 then (if j = 593 then 0x9730445690a882f60fff12350a118ae40cf else 0) else (if j = 724 then 0x77ad374ee1391df7aeac835a87e3ff53d02 else 0))))))

private def uHint (j : Nat) : Nat := (if j < 621 then (if j < 496 then (if j < 493 then (if j < 492 then (if j = 488 then 0x803776c7ff62d714ee1763b986ba02960d1 else 0) else (if j = 492 then 0x8036e7ebff56d7249216617946e1f0a00bc else 0)) else (if j < 495 then (if j = 493 then 0x8036a72fff5c14e5a21162b916f9fc9b4bd else 0) else (if j = 495 then 0x8036561bff6f1844a61266b906ae1b974b2 else 0))) else (if j < 510 then (if j < 497 then (if j = 496 then 0x8035b633ff7154250e2c64b856c2279a8a6 else 0) else (if j = 497 then 0x803666ebff605814ba17657836e20b9b8b5 else 0)) else (if j < 619 then (if j = 510 then 0x8000158d2b7d1f4fd5a047a8c69eed8c18d else 0) else (if j = 619 then 0x8000192a765170546de66dea75e58ea89f8 else 0)))) else (if j < 671 then (if j < 623 then (if j < 622 then (if j = 621 then 0x80001982685eaed47dbe726995e98fa5201 else 0) else (if j = 622 then 0x800018723254b0b5bdee69e9663d7fb71da else 0)) else (if j < 628 then (if j = 623 then 0x8000183a3449f4750a1566e9c61183b91df else 0) else (if j = 628 then 0x80001871e74935c6020266a8d63578bc9e5 else 0))) else (if j < 673 then (if j < 672 then (if j = 671 then 0x800018de064f7986ed329398c5a6db70a27 else 0) else (if j = 672 then 0x8003c333ff3b2198a5fe7f6497125d92154 else 0)) else (if j < 674 then (if j = 673 then 0x8001f4afff34a527c5bd846376ce6b8917a else 0) else (if j < 675 then (if j = 674 then 0x80008237ff596227f5e78123a6fa738b964 else 0) else (if j = 675 then 0x800012fbb35da35815d882e3970a638418a else 0))))))

private theorem pass000 :
    segment (fun k => checkPair 357 oHint uHint (357+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 357 oHint uHint (357+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 357 oHint uHint (357+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 357 oHint uHint (357+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 357 oHint uHint (357+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 357 oHint uHint (357+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 357 oHint uHint (357+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 357 oHint uHint (357+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 357 oHint uHint (357+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 357 oHint uHint (357+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 357 oHint uHint (357+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 357 oHint uHint (357+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 357 oHint uHint (357+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 357 oHint uHint (357+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 357 oHint uHint (357+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 357 oHint uHint (357+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 357 oHint uHint (357+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 357 oHint uHint (357+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 357 oHint uHint (357+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 357 oHint uHint (357+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 357 oHint uHint (357+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 357 oHint uHint (357+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 357 oHint uHint (357+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 357 oHint uHint (357+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 357 oHint uHint (357+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 357 oHint uHint (357+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 357 oHint uHint (357+k)) 416 10 := by
  decide +kernel


theorem checked : Rows 357 358 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment pass048 (append_segment pass064 pass080))) (append_segment (append_segment pass096 (append_segment pass112 pass128)) (append_segment (append_segment pass144 pass160) (append_segment pass176 pass192)))) (append_segment (append_segment (append_segment pass208 (append_segment pass224 pass240)) (append_segment (append_segment pass256 pass272) (append_segment pass288 pass304))) (append_segment (append_segment pass320 (append_segment pass336 pass352)) (append_segment (append_segment pass368 pass384) (append_segment pass400 pass416)))))

end Row357

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
