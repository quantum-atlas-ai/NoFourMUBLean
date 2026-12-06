import KernelAtlas.Seed1Check.PhysicalPairs.ThresholdBridge

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row301

private def oHint (j : Nat) : Nat := (if j < 472 then (if j < 421 then (if j < 387 then (if j < 385 then (if j = 384 then 0x3bf4a3e41a955e8ee30765085ffd4080eb4 else 0) else (if j < 386 then (if j = 385 then 0x3c34044831969d2ecaee5e87bffd5a80ebd else 0) else (if j = 386 then 0x34b363405c8e1caf4f106a459ffd44822c2 else 0))) else (if j < 388 then (if j = 387 then 0x37f2b42059939c3ee6e66686dffd4d842ab else 0) else (if j < 420 then (if j = 388 then 0x3434f3c407919f0f0f1e68075ffd267fad7 else 0) else (if j = 420 then 0x6db3f9ab022bd7184655afa6a3c09654fff else 0)))) else (if j < 468 then (if j < 466 then (if j = 421 then 0x7433392f172dd3381aa29de85418ae54bff else 0) else (if j < 467 then (if j = 466 then 0x3830d3c861981c1eb2f068076ffd7477ea6 else 0) else (if j = 467 then 0x3432d3cc1b971e7eab1464c7affd4f74ae3 else 0))) else (if j < 470 then (if j < 469 then (if j = 468 then 0x377224501a9a5e9e42ff67495ffd4178eba else 0) else (if j = 469 then 0x357154384b97dcae72f163c77ffd60782ca else 0)) else (if j < 471 then (if j = 470 then 0x3030b328798f9baf230f6a44dffd6c76ad5 else 0) else (if j = 471 then 0x312f236097919aff06ee6ec53ffd707aea7 else 0))))) else (if j < 660 then (if j < 475 then (if j < 473 then (if j = 472 then 0x2ff3a4001d925e7e9b1c65c70ffd257baf8 else 0) else (if j < 474 then (if j = 473 then 0x30b1d30441939e0ef72470c71ffd3777ac8 else 0) else (if j = 474 then 0x3030b3d05e93dcfe73056dc71ffd337bec6 else 0))) else (if j < 476 then (if j = 475 then 0x2caf629882901ceed32873c58ffd3f76ecf else 0) else (if j < 659 then (if j = 476 then 0x302fc37c53991d6e1f1d6b078ffd46712e3 else 0) else (if j = 659 then 0x81fc40ccd68fe27bcba918572ffd94a5a02 else 0)))) else (if j < 663 then (if j < 661 then (if j = 660 then 0x7b3d1054e69420bb23e917d52ffd809ca5c else 0) else (if j < 662 then (if j = 661 then 0x7b7d3038e891a1fb7fce1b577ffd679d63f else 0) else (if j = 662 then 0x843be1accb89e1aba7aa13588ffd8ca4e0a else 0))) else (if j < 668 then (if j < 664 then (if j = 663 then 0x89bea0f0c085e4dc9b8411d73ffd69bd5e7 else 0) else (if j = 664 then 0x7f3c6140d48d604b3fde13177ffd869ce43 else 0)) else (if j < 669 then (if j = 668 then 0x75fb00251c9b61aad3a923552ffd9098a2f else 0) else (if j = 669 then 0x7dfdb06cfa8d238bc7951b57cffd56a9e1a else 0))))))

private def uHint (j : Nat) : Nat := (if j < 542 then (if j < 463 then (if j < 344 then (if j < 342 then (if j = 340 then 0x803ff8c6a95a99abb9279a138859447c716 else 0) else (if j < 343 then (if j = 342 then 0x803ff82a3c451f3cd5719cd438d1267671c else 0) else (if j = 343 then 0x803ff726835bda1c9173a393f8913674b0a else 0))) else (if j < 345 then (if j = 344 then 0x803ff8625050ddac016e94d548494572f3b else 0) else (if j < 346 then (if j = 345 then 0x803ff75ec65bdaac811a9e14b8153776329 else 0) else (if j = 346 then 0x803ff8626349190c5dae9c53e8a15c6d71b else 0)))) else (if j < 538 then (if j < 536 then (if j = 463 then 0x800016da799cd1784a3662e60975cd74e13 else 0) else (if j < 537 then (if j = 536 then 0x800016165dba91f82e099c5ae9c4d772ad0 else 0) else (if j = 537 then 0x803ffc3a2d55d2f51efa42ea77b59fbe1cb else 0))) else (if j < 540 then (if j < 539 then (if j = 538 then 0x803ffae5fd489b452f29472a17f580c35bc else 0) else (if j = 539 then 0x803ffb59c2661aa4aafe4aea97896ec21d6 else 0)) else (if j < 541 then (if j = 540 then 0x803ffbc2235f99243ecf47e8a75d8bc71d9 else 0) else (if j = 541 then 0x803ffa358b56dd95d33f4d6ae7f172c19ae else 0))))) else (if j < 631 then (if j < 557 then (if j < 554 then (if j = 542 then 0x803ff9d5ee5aa0d4aafd4b68c7d15dc85d8 else 0) else (if j < 556 then (if j = 554 then 0x803ffada5a489755baec41294811a1be5cb else 0) else (if j = 556 then 0x803ff90e0245e045e72747e9986568c15c6 else 0))) else (if j < 573 then (if j < 571 then (if j = 557 then 0x803ffa961a499ad5d6fa492807bdaac7da7 else 0) else (if j = 571 then 0x8036768594ffe0b5b9566bd99e51fa585c7 else 0)) else (if j < 630 then (if j = 573 then 0x803737498affe0f4d1666958ae960858dc0 else 0) else (if j = 630 then 0x800016bde960f1456a7a55e355f316885c1 else 0)))) else (if j < 760 then (if j < 632 then (if j = 631 then 0x8000185dd639770775e65423660721899b1 else 0) else (if j < 753 then (if j = 632 then 0x80001469fc6fab57ca845663d60f27855ab else 0) else (if j = 753 then 0x800015a21b8de50c90d3579d493a4cb0d73 else 0))) else (if j < 780 then (if j < 778 then (if j = 760 then 0x800014ce357ba4be3cd454dc592a42bdd67 else 0) else (if j = 778 then 0x800018193e7b20c5b35868d6b9f65a97db7 else 0)) else (if j < 782 then (if j = 780 then 0x800017e14c8ae2351f2569d69a0e5d935bf else 0) else (if j = 782 then 0x800018ad4794dfe582dc6d56aa42628a1c5 else 0))))))

private theorem pass000 :
    segment (fun k => checkPair 301 oHint uHint (301+k)) 0 16 := by
  exact threshold_segment 301 oHint uHint 0 16 (by decide) (by decide) (by decide +kernel)


private theorem pass016 :
    segment (fun k => checkPair 301 oHint uHint (301+k)) 16 16 := by
  exact threshold_segment 301 oHint uHint 16 16 (by decide) (by decide) (by decide +kernel)


private theorem pass032 :
    segment (fun k => checkPair 301 oHint uHint (301+k)) 32 16 := by
  exact threshold_segment 301 oHint uHint 32 16 (by decide) (by decide) (by decide +kernel)


private theorem pass048 :
    segment (fun k => checkPair 301 oHint uHint (301+k)) 48 16 := by
  exact threshold_segment 301 oHint uHint 48 16 (by decide) (by decide) (by decide +kernel)


private theorem pass064 :
    segment (fun k => checkPair 301 oHint uHint (301+k)) 64 16 := by
  exact threshold_segment 301 oHint uHint 64 16 (by decide) (by decide) (by decide +kernel)


private theorem pass080 :
    segment (fun k => checkPair 301 oHint uHint (301+k)) 80 16 := by
  exact threshold_segment 301 oHint uHint 80 16 (by decide) (by decide) (by decide +kernel)


private theorem pass096 :
    segment (fun k => checkPair 301 oHint uHint (301+k)) 96 16 := by
  exact threshold_segment 301 oHint uHint 96 16 (by decide) (by decide) (by decide +kernel)


private theorem pass112 :
    segment (fun k => checkPair 301 oHint uHint (301+k)) 112 16 := by
  exact threshold_segment 301 oHint uHint 112 16 (by decide) (by decide) (by decide +kernel)


private theorem pass128 :
    segment (fun k => checkPair 301 oHint uHint (301+k)) 128 16 := by
  exact threshold_segment 301 oHint uHint 128 16 (by decide) (by decide) (by decide +kernel)


private theorem pass144 :
    segment (fun k => checkPair 301 oHint uHint (301+k)) 144 16 := by
  exact threshold_segment 301 oHint uHint 144 16 (by decide) (by decide) (by decide +kernel)


private theorem pass160 :
    segment (fun k => checkPair 301 oHint uHint (301+k)) 160 16 := by
  exact threshold_segment 301 oHint uHint 160 16 (by decide) (by decide) (by decide +kernel)


private theorem pass176 :
    segment (fun k => checkPair 301 oHint uHint (301+k)) 176 16 := by
  exact threshold_segment 301 oHint uHint 176 16 (by decide) (by decide) (by decide +kernel)


private theorem pass192 :
    segment (fun k => checkPair 301 oHint uHint (301+k)) 192 16 := by
  exact threshold_segment 301 oHint uHint 192 16 (by decide) (by decide) (by decide +kernel)


private theorem pass208 :
    segment (fun k => checkPair 301 oHint uHint (301+k)) 208 16 := by
  exact threshold_segment 301 oHint uHint 208 16 (by decide) (by decide) (by decide +kernel)


private theorem pass224 :
    segment (fun k => checkPair 301 oHint uHint (301+k)) 224 16 := by
  exact threshold_segment 301 oHint uHint 224 16 (by decide) (by decide) (by decide +kernel)


private theorem pass240 :
    segment (fun k => checkPair 301 oHint uHint (301+k)) 240 16 := by
  exact threshold_segment 301 oHint uHint 240 16 (by decide) (by decide) (by decide +kernel)


private theorem pass256 :
    segment (fun k => checkPair 301 oHint uHint (301+k)) 256 16 := by
  exact threshold_segment 301 oHint uHint 256 16 (by decide) (by decide) (by decide +kernel)


private theorem pass272 :
    segment (fun k => checkPair 301 oHint uHint (301+k)) 272 16 := by
  exact threshold_segment 301 oHint uHint 272 16 (by decide) (by decide) (by decide +kernel)


private theorem pass288 :
    segment (fun k => checkPair 301 oHint uHint (301+k)) 288 16 := by
  exact threshold_segment 301 oHint uHint 288 16 (by decide) (by decide) (by decide +kernel)


private theorem pass304 :
    segment (fun k => checkPair 301 oHint uHint (301+k)) 304 16 := by
  exact threshold_segment 301 oHint uHint 304 16 (by decide) (by decide) (by decide +kernel)


private theorem pass320 :
    segment (fun k => checkPair 301 oHint uHint (301+k)) 320 16 := by
  exact threshold_segment 301 oHint uHint 320 16 (by decide) (by decide) (by decide +kernel)


private theorem pass336 :
    segment (fun k => checkPair 301 oHint uHint (301+k)) 336 16 := by
  exact threshold_segment 301 oHint uHint 336 16 (by decide) (by decide) (by decide +kernel)


private theorem pass352 :
    segment (fun k => checkPair 301 oHint uHint (301+k)) 352 16 := by
  exact threshold_segment 301 oHint uHint 352 16 (by decide) (by decide) (by decide +kernel)


private theorem pass368 :
    segment (fun k => checkPair 301 oHint uHint (301+k)) 368 16 := by
  exact threshold_segment 301 oHint uHint 368 16 (by decide) (by decide) (by decide +kernel)


private theorem pass384 :
    segment (fun k => checkPair 301 oHint uHint (301+k)) 384 16 := by
  exact threshold_segment 301 oHint uHint 384 16 (by decide) (by decide) (by decide +kernel)


private theorem pass400 :
    segment (fun k => checkPair 301 oHint uHint (301+k)) 400 16 := by
  exact threshold_segment 301 oHint uHint 400 16 (by decide) (by decide) (by decide +kernel)


private theorem pass416 :
    segment (fun k => checkPair 301 oHint uHint (301+k)) 416 16 := by
  exact threshold_segment 301 oHint uHint 416 16 (by decide) (by decide) (by decide +kernel)


private theorem pass432 :
    segment (fun k => checkPair 301 oHint uHint (301+k)) 432 16 := by
  exact threshold_segment 301 oHint uHint 432 16 (by decide) (by decide) (by decide +kernel)


private theorem pass448 :
    segment (fun k => checkPair 301 oHint uHint (301+k)) 448 16 := by
  exact threshold_segment 301 oHint uHint 448 16 (by decide) (by decide) (by decide +kernel)


private theorem pass464 :
    segment (fun k => checkPair 301 oHint uHint (301+k)) 464 16 := by
  exact threshold_segment 301 oHint uHint 464 16 (by decide) (by decide) (by decide +kernel)


private theorem pass480 :
    segment (fun k => checkPair 301 oHint uHint (301+k)) 480 2 := by
  exact threshold_segment 301 oHint uHint 480 2 (by decide) (by decide) (by decide +kernel)


theorem checked : Rows 301 302 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment (append_segment pass048 pass064) (append_segment pass080 pass096))) (append_segment (append_segment (append_segment pass112 pass128) (append_segment pass144 pass160)) (append_segment (append_segment pass176 pass192) (append_segment pass208 pass224)))) (append_segment (append_segment (append_segment (append_segment pass240 pass256) (append_segment pass272 pass288)) (append_segment (append_segment pass304 pass320) (append_segment pass336 pass352))) (append_segment (append_segment (append_segment pass368 pass384) (append_segment pass400 pass416)) (append_segment (append_segment pass432 pass448) (append_segment pass464 pass480)))))

end Row301

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
