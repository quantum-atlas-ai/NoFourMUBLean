import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row396

private def oHint (j : Nat) : Nat := (if j < 642 then (if j < 639 then (if j < 637 then (if j = 636 then 0xbc98ecb1b59ba4aa0c016505db6ae585635 else 0) else (if j < 638 then (if j = 637 then 0xb9951db18a9a1e5b700178038b16a898214 else 0) else (if j = 638 then 0xb49c3b4dff9ba8694401600a9a96fb7ce40 else 0))) else (if j < 640 then (if j = 639 then 0xb8db9b6de99b694944015c094af3057c247 else 0) else (if j < 641 then (if j = 640 then 0xb7194c89c29ea17a98016b87ba9ed98a229 else 0) else (if j = 641 then 0xbfd68d75719ee16aec016a037b76c792a2d else 0)))) else (if j < 645 then (if j < 643 then (if j = 642 then 0xcad5be614ea71d5ae0156c001c26f28ee11 else 0) else (if j < 644 then (if j = 643 then 0xc191fee52a9d991c302c80401b4292a89f2 else 0) else (if j = 644 then 0xc5523f0d20a294dbd47986001b96a5a19cc else 0))) else (if j < 708 then (if j < 707 then (if j = 645 then 0xbf9a2c91caa1a419a40161864b53157de30 else 0) else (if j = 707 then 0xc215de1572991fbb200170416bd6b49761c else 0)) else (if j < 709 then (if j = 708 then 0xc1913f49299752bc6c8490001b0a6cb4db5 else 0) else (if j = 709 then 0xc7140ec5179f5a9b845176001be69ba35ff else 0)))))

private def uHint (j : Nat) : Nat := (if j < 757 then (if j < 603 then (if j < 549 then (if j < 547 then (if j = 486 then 0x80001b41de6e59c931ac831e95c245b4d88 else 0) else (if j = 547 then 0x80001622fa975818a5765e9919995f9d6bf else 0)) else (if j < 550 then (if j = 549 then 0x8000151ae6a2dac865825c9969b55e9e2b9 else 0) else (if j = 550 then 0x800015431593d41999a26117d97153a36c8 else 0))) else (if j < 754 then (if j < 752 then (if j = 603 then 0x80374b78e453d8a697b8589916e908927ff else 0) else (if j = 752 then 0x8000179a51901dc7d9b78665c79e2a69dd1 else 0)) else (if j < 756 then (if j = 754 then 0x8000170290921b185da282a647a619681ed else 0) else (if j = 756 then 0x8000177a8d8259a809f083e767a611629f4 else 0)))) else (if j < 767 then (if j < 761 then (if j < 759 then (if j = 757 then 0x800017fa8a9899173db787a6c7f603639e7 else 0) else (if j = 759 then 0x80001866828b1796c20f89e7b7e6085b9ef else 0)) else (if j < 762 then (if j = 761 then 0x800017daab911c38c92785a4f78a116ddee else 0) else (if j = 762 then 0x8000176eac865929418082e4f77e2565a08 else 0))) else (if j < 780 then (if j < 779 then (if j = 767 then 0x800017667186dad7b6008e67c8919064205 else 0) else (if j = 779 then 0x800016aea68b16b8dddf8c6879157f5fa02 else 0)) else (if j < 781 then (if j = 780 then 0x800017ca528f5bc65e2b8e6728619a6560d else 0) else (if j < 782 then (if j = 781 then 0x8000182e608858275e1b8fa72891a35fe09 else 0) else (if j = 782 then 0x800018164d951b06c1f88f66d88da463a01 else 0))))))

private theorem pass000 :
    segment (fun k => checkPair 396 oHint uHint (396+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 396 oHint uHint (396+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 396 oHint uHint (396+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 396 oHint uHint (396+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 396 oHint uHint (396+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 396 oHint uHint (396+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 396 oHint uHint (396+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 396 oHint uHint (396+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 396 oHint uHint (396+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 396 oHint uHint (396+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 396 oHint uHint (396+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 396 oHint uHint (396+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 396 oHint uHint (396+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 396 oHint uHint (396+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 396 oHint uHint (396+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 396 oHint uHint (396+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 396 oHint uHint (396+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 396 oHint uHint (396+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 396 oHint uHint (396+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 396 oHint uHint (396+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 396 oHint uHint (396+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 396 oHint uHint (396+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 396 oHint uHint (396+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 396 oHint uHint (396+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 396 oHint uHint (396+k)) 384 3 := by
  decide +kernel


theorem checked : Rows 396 397 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment pass048 (append_segment pass064 pass080))) (append_segment (append_segment pass096 (append_segment pass112 pass128)) (append_segment pass144 (append_segment pass160 pass176)))) (append_segment (append_segment (append_segment pass192 (append_segment pass208 pass224)) (append_segment pass240 (append_segment pass256 pass272))) (append_segment (append_segment pass288 (append_segment pass304 pass320)) (append_segment (append_segment pass336 pass352) (append_segment pass368 pass384)))))

end Row396

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
