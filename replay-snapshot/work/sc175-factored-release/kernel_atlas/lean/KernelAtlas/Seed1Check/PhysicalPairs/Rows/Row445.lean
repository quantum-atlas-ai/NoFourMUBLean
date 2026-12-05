import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row445

private def oHint (_ : Nat) : Nat := 0

private def uHint (j : Nat) : Nat := (if j < 556 then (if j < 511 then (if j < 482 then (if j < 479 then (if j < 478 then (if j = 477 then 0x80001912285e22c8bdc4a15ca6ea0272a2b else 0) else (if j = 478 then 0x800017ba3b62e7c7d5de9c5ae77e1471a29 else 0)) else (if j < 480 then (if j = 479 then 0x800017ca1e6ce3d905c19d1ab74a0c78224 else 0) else (if j < 481 then (if j = 480 then 0x8000176e2967a8b8c5a6999ad78a1c7461f else 0) else (if j = 481 then 0x8000179df575a4981a019b19d73e2375a2e else 0)))) else (if j < 484 then (if j < 483 then (if j = 482 then 0x80001805e467664899f7985af7262174a33 else 0) else (if j = 483 then 0x800017e65a4ba87881db9a1c3781f973231 else 0)) else (if j < 485 then (if j = 484 then 0x800018be1857a3792ddd9b9c86f9fe76634 else 0) else (if j < 486 then (if j = 485 then 0x80001629ed7828a88203941877aa2f78e2c else 0) else (if j = 486 then 0x80001851ea6ca128e60799db06ea1279237 else 0))))) else (if j < 529 then (if j < 520 then (if j < 512 then (if j = 511 then 0x800015fe8294d09fb0b27ea7f92154971a3 else 0) else (if j = 512 then 0x800375ee7b8d904ffccd82a788e950931bb else 0)) else (if j < 521 then (if j = 520 then 0x800017d6f883158aa90c81ed18a1508a98a else 0) else (if j < 528 then (if j = 521 then 0x800017eea387589a792282eb889d518e591 else 0) else (if j = 528 then 0x800019b27c7357b9917283ac97ed7085da5 else 0)))) else (if j < 542 then (if j < 538 then (if j = 529 then 0x8000190e6e845a99753b852b884d5a885a6 else 0) else (if j < 541 then (if j = 538 then 0x800018d5cf5ae548f20097d816464a8f209 else 0) else (if j = 541 then 0x800018858c636629161f94d9365e328ee15 else 0))) else (if j < 554 then (if j = 542 then 0x80001811ea6a67f889c698d8e5ee638c9fe else 0) else (if j < 555 then (if j = 554 then 0x800018aa3757e4696d9d9bd745da6d92df0 else 0) else (if j = 555 then 0x8000184a6967a478f1619d97e59a7c911e7 else 0)))))) else (if j < 602 then (if j < 585 then (if j < 560 then (if j < 559 then (if j = 556 then 0x80001839ea56e7f979cf97d845f6668fdfb else 0) else (if j = 559 then 0x80001746086426f94dd3951915fe5f8f601 else 0)) else (if j < 561 then (if j = 560 then 0x800017f259572669c1779997c59a84935e9 else 0) else (if j < 575 then (if j = 561 then 0x80001861f85fa56975be989865f658929fa else 0) else (if j = 575 then 0x803ff745718f541d0dffce96d7e67a34a16 else 0)))) else (if j < 589 then (if j < 586 then (if j = 585 then 0x80087512739a8ffffcde7fe658c189921b0 else 0) else (if j < 588 then (if j = 586 then 0x800945e270968feffcbc82a5e8ad7791dc4 else 0) else (if j = 588 then 0x800bb5e665910e6ffcf485258881748f5d6 else 0))) else (if j < 593 then (if j = 589 then 0x800015826fa4cebfb4c17aa7b9317498d8d else 0) else (if j < 599 then (if j = 593 then 0x800a462a4a9a0d1ffcee7f6628a179909d1 else 0) else (if j = 599 then 0x80001a56817cd3c9b95482eca7f56589d9e else 0))))) else (if j < 765 then (if j < 670 then (if j < 658 then (if j = 602 then 0x80001a2a7e7ad419218982ac77ed76861a1 else 0) else (if j = 658 then 0x803ce5713f944a5ffe6cafd927d29a40e27 else 0)) else (if j < 671 then (if j = 670 then 0x803ff441fcb59aa40f6ebe17eaa1cb9fc9b else 0) else (if j < 764 then (if j = 671 then 0x803ff281d8a9a3156b55c2169ad5a5a9897 else 0) else (if j = 764 then 0x80027cc2fb0063150e60bb9f35a61e5f228 else 0)))) else (if j < 772 then (if j < 766 then (if j = 765 then 0x8007dd1aec0064352642b31f761a1964a1a else 0) else (if j < 769 then (if j = 766 then 0x80381e9db06a9596720affdf6825495a552 else 0) else (if j = 769 then 0x80001a9e5a3ee2856283b39f555e2e6023c else 0))) else (if j < 775 then (if j = 772 then 0x80001a3a8f32a315ee6eb01fd5a22b60633 else 0) else (if j < 778 then (if j = 775 then 0x800019d6614ae4752e6dae5fb54e3763e37 else 0) else (if j = 778 then 0x80384ebd9d6b57f4e24fffde9849425e94e else 0)))))))

private theorem pass000 :
    segment (fun k => checkPair 445 oHint uHint (445+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 445 oHint uHint (445+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 445 oHint uHint (445+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 445 oHint uHint (445+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 445 oHint uHint (445+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 445 oHint uHint (445+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 445 oHint uHint (445+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 445 oHint uHint (445+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 445 oHint uHint (445+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 445 oHint uHint (445+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 445 oHint uHint (445+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 445 oHint uHint (445+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 445 oHint uHint (445+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 445 oHint uHint (445+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 445 oHint uHint (445+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 445 oHint uHint (445+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 445 oHint uHint (445+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 445 oHint uHint (445+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 445 oHint uHint (445+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 445 oHint uHint (445+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 445 oHint uHint (445+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 445 oHint uHint (445+k)) 336 2 := by
  decide +kernel


theorem checked : Rows 445 446 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 (append_segment pass048 pass064))) (append_segment (append_segment pass080 (append_segment pass096 pass112)) (append_segment pass128 (append_segment pass144 pass160)))) (append_segment (append_segment (append_segment pass176 pass192) (append_segment pass208 (append_segment pass224 pass240))) (append_segment (append_segment pass256 (append_segment pass272 pass288)) (append_segment pass304 (append_segment pass320 pass336)))))

end Row445

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
