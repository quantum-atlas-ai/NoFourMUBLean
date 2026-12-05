import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row386

private def oHint (j : Nat) : Nat := (if j < 613 then (if j < 610 then (if j < 609 then (if j = 608 then 0x64b099f0965fa4bffd32d99df7ccf3ab122 else 0) else (if j = 609 then 0x61ef0a107667a32ffd42d91e077d1ea4529 else 0)) else (if j < 611 then (if j = 610 then 0x64316a50b96461fffd0fdf5c87ece1b310d else 0) else (if j < 612 then (if j = 611 then 0x61f09a38a266a1fffd24de5c47a507aed13 else 0) else (if j = 612 then 0x6031bab88463a3effd0fdd9c9780f5b710a else 0)))) else (if j < 616 then (if j < 614 then (if j = 613 then 0x60b27b64b668e08ffcd1e3dc7784cdbb906 else 0) else (if j < 615 then (if j = 614 then 0x5e718b2cb76f5eeffcdce5db4754f3b8107 else 0) else (if j = 615 then 0x5fb0caa4d070decffce3e61bc790f6ae513 else 0))) else (if j < 617 then (if j = 616 then 0x60704a74a16a22cffcfadf5da758fda892d else 0) else (if j < 618 then (if j = 617 then 0x5f302a209b6861bffd2de39d37bd03a4d14 else 0) else (if j = 618 then 0x52750c6caf7d173ffcd8fe9c1710afbf4cf else 0)))))

private def uHint (j : Nat) : Nat := (if j < 413 then (if j < 408 then (if j < 405 then (if j < 404 then (if j = 403 then 0x80001732898d68d5d16c6625e852598d96b else 0) else (if j = 404 then 0x800017e6cb8ee8a5710c6126a83e5f91964 else 0)) else (if j < 406 then (if j = 405 then 0x800017b29a9764f5856465e6387e548f55c else 0) else (if j < 407 then (if j = 406 then 0x800018b6c79f24d489176566187e6290d4d else 0) else (if j = 407 then 0x800017e6849fe6f4cd5e68a538966a8b156 else 0)))) else (if j < 410 then (if j < 409 then (if j = 408 then 0x800017ae50a16474f5bb6da4d8ae6088d53 else 0) else (if j = 409 then 0x8000185a708f24d6056a6a25786a568b966 else 0)) else (if j < 411 then (if j = 410 then 0x800018eeb790a485bd0a64e6286a5590961 else 0) else (if j < 412 then (if j = 411 then 0x800018f267a12115257f6de4f8aa5a8ad50 else 0) else (if j = 412 then 0x800018224499a12609bb6e2508a24d89560 else 0))))) else (if j < 439 then (if j < 415 then (if j < 414 then (if j = 413 then 0x800018824cb05fe479ba6ee488f65e89142 else 0) else (if j = 414 then 0x800017ce4b9ae4b609886a24e8c65289167 else 0)) else (if j < 436 then (if j = 415 then 0x80001886819e6585912265a518fa4d8c562 else 0) else (if j < 438 then (if j = 436 then 0x800018bd7aca95b41aba91605466d44ae91 else 0) else (if j = 438 then 0x8000193129d194a4d2b3931fc4a6d647e8b else 0)))) else (if j < 672 then (if j < 453 then (if j = 439 then 0x800018715dc2d774eebc8f20749ace4a695 else 0) else (if j = 453 then 0x800016c23d63b28625d67fe534caf347a66 else 0)) else (if j < 710 then (if j = 672 then 0x803ff631f3b513f9c20aba21147ad37d51f else 0) else (if j < 745 then (if j = 710 then 0x803ff5fedeab48e61ae6842dd35ad16ddaf else 0) else (if j = 745 then 0x8009cffc086fa185eeab95dc659e397864b else 0))))))

private theorem pass000 :
    segment (fun k => checkPair 386 oHint uHint (386+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 386 oHint uHint (386+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 386 oHint uHint (386+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 386 oHint uHint (386+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 386 oHint uHint (386+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 386 oHint uHint (386+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 386 oHint uHint (386+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 386 oHint uHint (386+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 386 oHint uHint (386+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 386 oHint uHint (386+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 386 oHint uHint (386+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 386 oHint uHint (386+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 386 oHint uHint (386+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 386 oHint uHint (386+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 386 oHint uHint (386+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 386 oHint uHint (386+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 386 oHint uHint (386+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 386 oHint uHint (386+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 386 oHint uHint (386+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 386 oHint uHint (386+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 386 oHint uHint (386+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 386 oHint uHint (386+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 386 oHint uHint (386+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 386 oHint uHint (386+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 386 oHint uHint (386+k)) 384 13 := by
  decide +kernel


theorem checked : Rows 386 387 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment pass048 (append_segment pass064 pass080))) (append_segment (append_segment pass096 (append_segment pass112 pass128)) (append_segment pass144 (append_segment pass160 pass176)))) (append_segment (append_segment (append_segment pass192 (append_segment pass208 pass224)) (append_segment pass240 (append_segment pass256 pass272))) (append_segment (append_segment pass288 (append_segment pass304 pass320)) (append_segment (append_segment pass336 pass352) (append_segment pass368 pass384)))))

end Row386

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
