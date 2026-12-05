import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row216

private def oHint (j : Nat) : Nat := (if j < 480 then (if j < 402 then (if j < 400 then (if j < 399 then (if j = 398 then 0x489545f4c2abf5e89199385d1ffeae3c5ab else 0) else (if j = 399 then 0x4655b664dc9cf728f574331d2ffec53d5a3 else 0)) else (if j < 401 then (if j = 400 then 0x479426a8dc99389945492ddd5ffee438da6 else 0) else (if j = 401 then 0x49d3f6d8ee8c3a29354a2bddeffed13a5b3 else 0))) else (if j < 478 then (if j < 477 then (if j = 402 then 0x489425b0c5acb5e8f98937dd1ffec8381a3 else 0) else (if j = 477 then 0x4d137658c29ef868559d321e7ffe9b3b1c5 else 0)) else (if j < 479 then (if j = 478 then 0x49d34660b7a4b718b58c331e3ffec2385aa else 0) else (if j = 479 then 0x4ed315a0c7a7f7d89999369ddffea2379c5 else 0)))) else (if j < 484 then (if j < 482 then (if j < 481 then (if j = 480 then 0x4e926650c69ff94901612dde1ffec834dc7 else 0) else (if j = 481 then 0x4c92d5d49db1b61859ba3bde4ffe9c38daa else 0)) else (if j < 483 then (if j = 482 then 0x5210a65c8ea638d889a031df9ffeab331c4 else 0) else (if j = 483 then 0x4cd1f67cc498b8f905782fdeeffeca355ae else 0))) else (if j < 486 then (if j < 485 then (if j = 484 then 0x53510624b59eb9a8759d311f9ffe9c341d1 else 0) else (if j = 485 then 0x5090e5809ab2f758c59f375e8ffeba309b9 else 0)) else (if j < 639 then (if j = 486 then 0x52517598a2ad37b825c93bdf2ffe80365c2 else 0) else (if j < 710 then (if j = 639 then 0x2b9d14afb3e00c2b8010007def00e5a08f6 else 0) else (if j = 710 then 0x2add82e369e784ab4532007d4f00eba14f8 else 0))))))

private def uHint (j : Nat) : Nat := (if j < 487 then (if j < 369 then (if j < 363 then (if j < 309 then (if j < 274 then (if j = 264 then 0x80001d168e4a217505a970311542398e16e else 0) else (if j < 277 then (if j = 274 then 0x800016a2578643daa2fd8da248e51d73282 else 0) else (if j = 277 then 0x8002671e5d86001b4aeb8ca1c8d13671e7f else 0))) else (if j < 361 then (if j = 309 then 0x80001642598104aabb1789a2a8c12272295 else 0) else (if j < 362 then (if j = 361 then 0x80001a6e7896cd853e6d8a5ffb08f1522de else 0) else (if j = 362 then 0x80001912609f94356e418620babd0457acc else 0)))) else (if j < 366 then (if j < 364 then (if j = 363 then 0x8000174aac96d656562c86606a71115c2c2 else 0) else (if j < 365 then (if j = 364 then 0x80001a4242a3d1e40a8289a14b04e451edd else 0) else (if j = 365 then 0x8000193a8998530462828b214acce5542d9 else 0))) else (if j < 367 then (if j = 366 then 0x800018e6858f52a69635875fba891c596c5 else 0) else (if j < 368 then (if j = 367 then 0x80001a365690d464ea5c88a0cab0fd572cf else 0) else (if j = 368 then 0x8000185672925406166c87208a850f57ace else 0))))) else (if j < 387 then (if j < 376 then (if j < 370 then (if j = 369 then 0x800019fa3a915314ea9b88e12ab4f9536da else 0) else (if j < 371 then (if j = 370 then 0x80001a0df0a295740ead88623ab0f3522d7 else 0) else (if j = 371 then 0x800018aa10a757f4e67484621a8907576c9 else 0))) else (if j < 377 then (if j = 376 then 0x800018aa619418d54e4488a1ca410e5b6b8 else 0) else (if j < 378 then (if j = 377 then 0x800019d245989723c2858b628a80ee55ac8 else 0) else (if j = 378 then 0x8000184a5194975552838f6369f50e55aad else 0)))) else (if j < 474 then (if j < 471 then (if j = 387 then 0x8035d731d2e613999d286a154ffd6b6360e else 0) else (if j < 472 then (if j = 471 then 0x803616f1efe8123935426ad4cffd6365612 else 0) else (if j = 472 then 0x8036675182e3126ae54068560ffd7c60e01 else 0))) else (if j < 475 then (if j = 474 then 0x8036d6e9c9e6537a391c6b150ffd6b62a0f else 0) else (if j < 476 then (if j = 475 then 0x8036465dbbe3157a014a6dd4cffd6764208 else 0) else (if j = 476 then 0x8036b705a1e19349d16e6e15fffd6463df8 else 0)))))) else (if j < 684 then (if j < 678 then (if j < 672 then (if j < 488 then (if j = 487 then 0x800018c141a0a47729f54a12891a8594a96 else 0) else (if j < 493 then (if j = 488 then 0x800018b1948f241701fd5152c8e28395284 else 0) else (if j = 493 then 0x80001815797ea4e826294e1458b6809727e else 0))) else (if j < 676 then (if j = 672 then 0x80001791db79178a2e4d82d0894599a6e6d else 0) else (if j < 677 then (if j = 676 then 0x800017cd938c14ea3e5f7fce79998eaa282 else 0) else (if j = 677 then 0x80001a613c899609025f7b8dea158ea628c else 0)))) else (if j < 681 then (if j < 679 then (if j = 678 then 0x80001cf0c67f1aa84247784eca797fa4286 else 0) else (if j < 680 then (if j = 679 then 0x80001aa1098798895e4c7b0e9a1581a8a86 else 0) else (if j = 680 then 0x80001dc87b8a5698027e750c1ab17ea82a2 else 0))) else (if j < 682 then (if j = 681 then 0x80001b70f68ed8886a4d780e9a4d88a4e8b else 0) else (if j < 683 then (if j = 682 then 0x800018994b969769c2467b8f19c98aa9684 else 0) else (if j = 683 then 0x800019bd2e9894f91e62794d9a118fa7e93 else 0))))) else (if j < 715 then (if j < 687 then (if j < 685 then (if j = 684 then 0x8002cffc097d1b77826e728e3abd7ea4e94 else 0) else (if j < 686 then (if j = 685 then 0x80001b60af9516493a6b774c9a597aabe9d else 0) else (if j = 686 then 0x80001b1ccc9a1888b24b754e6a5583a7693 else 0))) else (if j < 713 then (if j = 687 then 0x8000193500a1d529ba6177cd2a1582ac69a else 0) else (if j < 714 then (if j = 713 then 0x80033ffc417eda36be75710e3ac987a2298 else 0) else (if j = 714 then 0x800bdffc6a66df46f25073937a35a399268 else 0)))) else (if j < 718 then (if j < 716 then (if j = 715 then 0x80001df843941478469270caaad978ac6b7 else 0) else (if j < 717 then (if j = 716 then 0x80001e8c0f8f57c85a7d72cb6ae96fac6a7 else 0) else (if j = 717 then 0x80001eb02b8b59f7de656fcd1ae176a82a4 else 0))) else (if j < 719 then (if j = 718 then 0x80069ffc28771a677a7a6f4f2a8d8fa2e95 else 0) else (if j < 723 then (if j = 719 then 0x80001e444091d508268b734c0ac978a92a8 else 0) else (if j = 723 then 0x80079ffc5a6b5d375e526fd15a79939ea83 else 0)))))))

private theorem pass000 :
    segment (fun k => checkPair 216 oHint uHint (216+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 216 oHint uHint (216+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 216 oHint uHint (216+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 216 oHint uHint (216+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 216 oHint uHint (216+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 216 oHint uHint (216+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 216 oHint uHint (216+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 216 oHint uHint (216+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 216 oHint uHint (216+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 216 oHint uHint (216+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 216 oHint uHint (216+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 216 oHint uHint (216+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 216 oHint uHint (216+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 216 oHint uHint (216+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 216 oHint uHint (216+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 216 oHint uHint (216+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 216 oHint uHint (216+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 216 oHint uHint (216+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 216 oHint uHint (216+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 216 oHint uHint (216+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 216 oHint uHint (216+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 216 oHint uHint (216+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 216 oHint uHint (216+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 216 oHint uHint (216+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 216 oHint uHint (216+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 216 oHint uHint (216+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 216 oHint uHint (216+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 216 oHint uHint (216+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 216 oHint uHint (216+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 216 oHint uHint (216+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 216 oHint uHint (216+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 216 oHint uHint (216+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 216 oHint uHint (216+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 216 oHint uHint (216+k)) 528 16 := by
  decide +kernel


private theorem pass544 :
    segment (fun k => checkPair 216 oHint uHint (216+k)) 544 16 := by
  decide +kernel


private theorem pass560 :
    segment (fun k => checkPair 216 oHint uHint (216+k)) 560 7 := by
  decide +kernel


theorem checked : Rows 216 217 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 pass048)) (append_segment (append_segment pass064 pass080) (append_segment pass096 (append_segment pass112 pass128)))) (append_segment (append_segment (append_segment pass144 pass160) (append_segment pass176 pass192)) (append_segment (append_segment pass208 pass224) (append_segment pass240 (append_segment pass256 pass272))))) (append_segment (append_segment (append_segment (append_segment pass288 pass304) (append_segment pass320 pass336)) (append_segment (append_segment pass352 pass368) (append_segment pass384 (append_segment pass400 pass416)))) (append_segment (append_segment (append_segment pass432 pass448) (append_segment pass464 pass480)) (append_segment (append_segment pass496 pass512) (append_segment pass528 (append_segment pass544 pass560))))))

end Row216

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
