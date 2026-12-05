import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row444

private def oHint (_ : Nat) : Nat := 0

private def uHint (j : Nat) : Nat := (if j < 575 then (if j < 511 then (if j < 481 then (if j < 479 then (if j < 478 then (if j = 477 then 0x800018a62662a3a8bdc19b9b07b2177b9f4 else 0) else (if j = 478 then 0x8000174e39676887e1da9619384a287b5f0 else 0)) else (if j < 480 then (if j = 479 then 0x800017561c70a4d90dbf9719281620811ec else 0) else (if j = 480 then 0x800016fe276ba988d1a49359185e307e5e5 else 0))) else (if j < 483 then (if j < 482 then (if j = 481 then 0x80001731f379e5681dfe95186812337e9f6 else 0) else (if j = 482 then 0x80001795e16ba728a5f491995802337e1fa else 0)) else (if j < 484 then (if j = 483 then 0x800017725650694895d893da684a107d1f9 else 0) else (if j < 485 then (if j = 484 then 0x80001846145c247935db955ad7c6137f5fe else 0) else (if j = 485 then 0x800015bdeb7be97896008dd6f87e3f821f4 else 0))))) else (if j < 528 then (if j < 513 then (if j < 512 then (if j = 511 then 0x800015ee8b988f3facb57668a9fd639e559 else 0) else (if j = 512 then 0x8002f5d686908f8ffcc77b2839b95d99d75 else 0)) else (if j < 520 then (if j = 513 then 0x8000166a799651fd791374e789e579a0555 else 0) else (if j < 521 then (if j = 520 then 0x8000177b0a87149aecfe7d2c098d4697d4d else 0) else (if j = 521 then 0x8000178eb58b57cab1157f2a7985469ad55 else 0)))) else (if j < 554 then (if j < 529 then (if j = 528 then 0x8000195686779729bd697fab58cd6691d6f else 0) else (if j = 529 then 0x800018b678885a19a53181aa59255193d70 else 0)) else (if j < 556 then (if j = 554 then 0x8000189a3657245989a199d726ae5e97dc3 else 0) else (if j < 560 then (if j = 556 then 0x80001829eb55a7d99dd095d7e6c659961cc else 0) else (if j = 560 then 0x800017e256566659dd7c9817866e73989bb else 0)))))) else (if j < 595 then (if j < 590 then (if j < 586 then (if j < 585 then (if j = 575 then 0x803ff745648ad3ccd22ed49498ea63435bf else 0) else (if j = 585 then 0x800904fe789d0f5ffcdc7966a9719898174 else 0)) else (if j < 588 then (if j = 586 then 0x800965d276990f3ffcbb7c664959849798a else 0) else (if j < 589 then (if j = 588 then 0x800ba5d66c92ce4ffcec7fa5d91d81941a1 else 0) else (if j = 589 then 0x800015527aa98cfffcb971e87a2582a153d else 0)))) else (if j < 592 then (if j < 591 then (if j = 590 then 0x8000161260a3125f389876e749ed71a095b else 0) else (if j = 591 then 0x8000162a7398924fc4877b6799d1559e96e else 0)) else (if j < 593 then (if j = 592 then 0x8000851e65a84f0ffcbd71a869c57f9f160 else 0) else (if j < 594 then (if j = 593 then 0x800a2612539c4d2ffce07a26992986945a4 else 0) else (if j = 594 then 0x8000155e729793de68fd776759b57a9fd5d else 0))))) else (if j < 670 then (if j < 602 then (if j < 599 then (if j = 595 then 0x8000167a4b9fd3bd3d0a74e699e987a0956 else 0) else (if j = 599 then 0x800019fa89815349e54c7eeb38e15a96567 else 0)) else (if j < 637 then (if j = 602 then 0x800019d2847f53994d837eab18d16d9216b else 0) else (if j < 658 then (if j = 637 then 0x803a072da0f392954e4d40e91ffd3a631a8 else 0) else (if j = 658 then 0x803d656138910abffe7db8d7580a8846a10 else 0)))) else (if j < 707 then (if j < 671 then (if j = 670 then 0x803ff43e02aedb23f783c11a1a9dee9ac5d else 0) else (if j = 671 then 0x803ff291d9a4e2655f72c4d8cad9caa4457 else 0)) else (if j < 766 then (if j = 707 then 0x803a861191f5d2f5269c43a92ffd4661198 else 0) else (if j < 778 then (if j = 766 then 0x80370e55b66a95b6521cffdef86d666110f else 0) else (if j = 778 then 0x80372e6da56b5804d65effde288d606510b else 0)))))))

private theorem pass000 :
    segment (fun k => checkPair 444 oHint uHint (444+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 444 oHint uHint (444+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 444 oHint uHint (444+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 444 oHint uHint (444+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 444 oHint uHint (444+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 444 oHint uHint (444+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 444 oHint uHint (444+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 444 oHint uHint (444+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 444 oHint uHint (444+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 444 oHint uHint (444+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 444 oHint uHint (444+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 444 oHint uHint (444+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 444 oHint uHint (444+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 444 oHint uHint (444+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 444 oHint uHint (444+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 444 oHint uHint (444+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 444 oHint uHint (444+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 444 oHint uHint (444+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 444 oHint uHint (444+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 444 oHint uHint (444+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 444 oHint uHint (444+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 444 oHint uHint (444+k)) 336 3 := by
  decide +kernel


theorem checked : Rows 444 445 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 (append_segment pass048 pass064))) (append_segment (append_segment pass080 (append_segment pass096 pass112)) (append_segment pass128 (append_segment pass144 pass160)))) (append_segment (append_segment (append_segment pass176 pass192) (append_segment pass208 (append_segment pass224 pass240))) (append_segment (append_segment pass256 (append_segment pass272 pass288)) (append_segment pass304 (append_segment pass320 pass336)))))

end Row444

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
