import KernelAtlas.Seed1Check.PhysicalPairs.CachedBridge

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row321

private def oHint (j : Nat) : Nat := (if j < 372 then (if j < 354 then (if j < 351 then (if j < 349 then (if j = 348 then 0xbfa3bc3d688c401e9db7a2d6371529f3d60 else 0) else (if j < 350 then (if j = 349 then 0xc564dc2d6b8c401ff960a71447451afa955 else 0) else (if j = 350 then 0xca251cc94688064f0149ac945744dcffd6a else 0))) else (if j < 352 then (if j = 351 then 0xce670cd95b82c80fe4efb3529750d4ffd71 else 0) else (if j < 353 then (if j = 352 then 0xc265ebb17a860a8ffcdea51477711cf1571 else 0) else (if j = 353 then 0xcda97cd9557c0cefb0ceb3d36724d7ffd68 else 0)))) else (if j < 357 then (if j < 355 then (if j = 354 then 0xc9a85c5d667f8c5fd0ceb053a750eeffd4d else 0) else (if j < 356 then (if j = 355 then 0xcae9cc91647ad08ffc87b0d3c71103fed45 else 0) else (if j = 356 then 0xceaa6cbd587a4e1ffcb2bbd28720e6fd14f else 0))) else (if j < 358 then (if j = 357 then 0xccab4cd569778f3ffc93b75177311cfc536 else 0) else (if j < 359 then (if j = 358 then 0xc8aa5ca16f784d4f70d9afd2477905ffd41 else 0) else (if j = 359 then 0xc6ebcca94b73926eacedb4958708f1ffd2a else 0))))) else (if j < 449 then (if j < 375 then (if j < 373 then (if j = 372 then 0xd2edad2133730f8ff0c5c79246f8cfffd3a else 0) else (if j < 374 then (if j = 373 then 0xcfee6d39406f920fc4a2c453369d0cffd0c else 0) else (if j = 374 then 0xc9ed1ce554724f6f2ceab8126760faffd2f else 0))) else (if j < 441 then (if j = 375 then 0xcead1ccd54748e3ffcc5c5d037510bf493a else 0) else (if j < 442 then (if j = 441 then 0xc92bfcbd557391cf30c7b91426f90dffd13 else 0) else (if j = 442 then 0xc7ad2d216b6f521ed4bab4d366d94affcf7 else 0)))) else (if j < 452 then (if j < 450 then (if j = 449 then 0xce710d15336a11fffcc4d5d1e69140ed0f1 else 0) else (if j < 451 then (if j = 450 then 0xcdadfd155470cf3fc8c1c2d1172121ffcfd else 0) else (if j = 451 then 0xccf0cd753b67d30f54c5c853c66d38ffcd0 else 0))) else (if j < 454 then (if j < 453 then (if j = 452 then 0xd12e7cf13270d05ffccccf51f6ecf3f7d1c else 0) else (if j = 453 then 0xd1715d3d206b110ffcd6cf91d6e8f5fad0d else 0)) else (if j < 455 then (if j = 454 then 0xcf303d454c6dce7ffcc7cacf17353cf8cf8 else 0) else (if j = 455 then 0xcfb37dd93562501ffcced5d0d68960ff898 else 0))))))

private def uHint (j : Nat) : Nat := (if j < 481 then (if j < 440 then (if j < 400 then (if j < 398 then (if j = 345 then 0x803ffaf659665b056246646985f22acad0d else 0) else (if j < 399 then (if j = 398 then 0x803d6ffd9357d7185596fad575fb034890c else 0) else (if j = 399 then 0x803dcffdff361af88568fa14461b0941130 else 0))) else (if j < 404 then (if j < 401 then (if j = 400 then 0x803deffe08319f482145fad4a6170840d2d else 0) else (if j = 401 then 0x803d9ffe2d1f5d98f94ef354765f103fd34 else 0)) else (if j < 410 then (if j = 404 then 0x800019a679512fe788f0a02494f66b9d11f else 0) else (if j = 410 then 0x80001a4a7e54ac07bce6a36484fa6698929 else 0)))) else (if j < 477 then (if j < 460 then (if j < 459 then (if j = 440 then 0x803d526171bc100c7ae847a1a7bac5ffc11 else 0) else (if j = 459 then 0x800017b662652d24aa277624a59329679ad else 0)) else (if j < 461 then (if j = 460 then 0x8000168e4763ad45566471e3f5bf396b5a0 else 0) else (if j = 461 then 0x800017be3366edb4ea337663a59b39691a4 else 0))) else (if j < 479 then (if j < 478 then (if j = 477 then 0x803cdffd814d96c8e1b5f216464af84b10e else 0) else (if j = 478 then 0x803ceffda7441a7829a6f755a6370147110 else 0)) else (if j < 480 then (if j = 479 then 0x803c4ffd9d4c5579319ef295f64b16484fd else 0) else (if j = 480 then 0x803ccffdad431c28e15df35616330947d0d else 0))))) else (if j < 580 then (if j < 486 then (if j < 483 then (if j < 482 then (if j = 481 then 0x803c7ffd4861552829e4f616963b034d8e9 else 0) else (if j = 482 then 0x803bdffd425398c895cdee975666fb4e8f2 else 0)) else (if j < 484 then (if j = 483 then 0x803c4ffded27db18d19df11546871443516 else 0) else (if j = 484 then 0x803b9ffd9041d62945c4eb16a697094b0ff else 0))) else (if j < 577 then (if j < 575 then (if j = 486 then 0x803baffd4e5d9198ddf9ed97168301508e5 else 0) else (if j = 575 then 0x80001ba99b60aeb491f2bc95f5eab051235 else 0)) else (if j < 578 then (if j = 577 then 0x80001b958851ec36120dbe1645deb150e2e else 0) else (if j = 578 then 0x80001ba99a5fe934964dbb96b5eab053e21 else 0)))) else (if j < 652 then (if j < 646 then (if j < 582 then (if j = 580 then 0x80001ba18e4fa596027abc16f5deb452a20 else 0) else (if j = 582 then 0x80001bd5675a65f5de6dbfd6b5d6b553613 else 0)) else (if j < 650 then (if j = 646 then 0x80001b516e676d95c5dfbad6660aaa5362a else 0) else (if j = 650 then 0x80001b096c622836ee12ba970612aa53e1e else 0))) else (if j < 745 then (if j < 697 then (if j = 652 then 0x80001b79746062d58ea4b91715f2b953a1a else 0) else (if j = 697 then 0x800015832d5164d6723da21aa6aaec146e6 else 0)) else (if j < 749 then (if j = 745 then 0x80007b8c01c9a324929ea355d78ee61a2e0 else 0) else (if j = 749 then 0x800c5dd001a0a2b4f29c989867f69741685 else 0))))))

private theorem pass000 :
    segment (fun k => checkPair 321 oHint uHint (321+k)) 0 16 := by
  exact cached_segment 321 oHint uHint 0 16 (by decide) (by decide) (by decide +kernel)


private theorem pass016 :
    segment (fun k => checkPair 321 oHint uHint (321+k)) 16 16 := by
  exact cached_segment 321 oHint uHint 16 16 (by decide) (by decide) (by decide +kernel)


private theorem pass032 :
    segment (fun k => checkPair 321 oHint uHint (321+k)) 32 16 := by
  exact cached_segment 321 oHint uHint 32 16 (by decide) (by decide) (by decide +kernel)


private theorem pass048 :
    segment (fun k => checkPair 321 oHint uHint (321+k)) 48 16 := by
  exact cached_segment 321 oHint uHint 48 16 (by decide) (by decide) (by decide +kernel)


private theorem pass064 :
    segment (fun k => checkPair 321 oHint uHint (321+k)) 64 16 := by
  exact cached_segment 321 oHint uHint 64 16 (by decide) (by decide) (by decide +kernel)


private theorem pass080 :
    segment (fun k => checkPair 321 oHint uHint (321+k)) 80 16 := by
  exact cached_segment 321 oHint uHint 80 16 (by decide) (by decide) (by decide +kernel)


private theorem pass096 :
    segment (fun k => checkPair 321 oHint uHint (321+k)) 96 16 := by
  exact cached_segment 321 oHint uHint 96 16 (by decide) (by decide) (by decide +kernel)


private theorem pass112 :
    segment (fun k => checkPair 321 oHint uHint (321+k)) 112 16 := by
  exact cached_segment 321 oHint uHint 112 16 (by decide) (by decide) (by decide +kernel)


private theorem pass128 :
    segment (fun k => checkPair 321 oHint uHint (321+k)) 128 16 := by
  exact cached_segment 321 oHint uHint 128 16 (by decide) (by decide) (by decide +kernel)


private theorem pass144 :
    segment (fun k => checkPair 321 oHint uHint (321+k)) 144 16 := by
  exact cached_segment 321 oHint uHint 144 16 (by decide) (by decide) (by decide +kernel)


private theorem pass160 :
    segment (fun k => checkPair 321 oHint uHint (321+k)) 160 16 := by
  exact cached_segment 321 oHint uHint 160 16 (by decide) (by decide) (by decide +kernel)


private theorem pass176 :
    segment (fun k => checkPair 321 oHint uHint (321+k)) 176 16 := by
  exact cached_segment 321 oHint uHint 176 16 (by decide) (by decide) (by decide +kernel)


private theorem pass192 :
    segment (fun k => checkPair 321 oHint uHint (321+k)) 192 16 := by
  exact cached_segment 321 oHint uHint 192 16 (by decide) (by decide) (by decide +kernel)


private theorem pass208 :
    segment (fun k => checkPair 321 oHint uHint (321+k)) 208 16 := by
  exact cached_segment 321 oHint uHint 208 16 (by decide) (by decide) (by decide +kernel)


private theorem pass224 :
    segment (fun k => checkPair 321 oHint uHint (321+k)) 224 16 := by
  exact cached_segment 321 oHint uHint 224 16 (by decide) (by decide) (by decide +kernel)


private theorem pass240 :
    segment (fun k => checkPair 321 oHint uHint (321+k)) 240 16 := by
  exact cached_segment 321 oHint uHint 240 16 (by decide) (by decide) (by decide +kernel)


private theorem pass256 :
    segment (fun k => checkPair 321 oHint uHint (321+k)) 256 16 := by
  exact cached_segment 321 oHint uHint 256 16 (by decide) (by decide) (by decide +kernel)


private theorem pass272 :
    segment (fun k => checkPair 321 oHint uHint (321+k)) 272 16 := by
  exact cached_segment 321 oHint uHint 272 16 (by decide) (by decide) (by decide +kernel)


private theorem pass288 :
    segment (fun k => checkPair 321 oHint uHint (321+k)) 288 16 := by
  exact cached_segment 321 oHint uHint 288 16 (by decide) (by decide) (by decide +kernel)


private theorem pass304 :
    segment (fun k => checkPair 321 oHint uHint (321+k)) 304 16 := by
  exact cached_segment 321 oHint uHint 304 16 (by decide) (by decide) (by decide +kernel)


private theorem pass320 :
    segment (fun k => checkPair 321 oHint uHint (321+k)) 320 16 := by
  exact cached_segment 321 oHint uHint 320 16 (by decide) (by decide) (by decide +kernel)


private theorem pass336 :
    segment (fun k => checkPair 321 oHint uHint (321+k)) 336 16 := by
  exact cached_segment 321 oHint uHint 336 16 (by decide) (by decide) (by decide +kernel)


private theorem pass352 :
    segment (fun k => checkPair 321 oHint uHint (321+k)) 352 16 := by
  exact cached_segment 321 oHint uHint 352 16 (by decide) (by decide) (by decide +kernel)


private theorem pass368 :
    segment (fun k => checkPair 321 oHint uHint (321+k)) 368 16 := by
  exact cached_segment 321 oHint uHint 368 16 (by decide) (by decide) (by decide +kernel)


private theorem pass384 :
    segment (fun k => checkPair 321 oHint uHint (321+k)) 384 16 := by
  exact cached_segment 321 oHint uHint 384 16 (by decide) (by decide) (by decide +kernel)


private theorem pass400 :
    segment (fun k => checkPair 321 oHint uHint (321+k)) 400 16 := by
  exact cached_segment 321 oHint uHint 400 16 (by decide) (by decide) (by decide +kernel)


private theorem pass416 :
    segment (fun k => checkPair 321 oHint uHint (321+k)) 416 16 := by
  exact cached_segment 321 oHint uHint 416 16 (by decide) (by decide) (by decide +kernel)


private theorem pass432 :
    segment (fun k => checkPair 321 oHint uHint (321+k)) 432 16 := by
  exact cached_segment 321 oHint uHint 432 16 (by decide) (by decide) (by decide +kernel)


private theorem pass448 :
    segment (fun k => checkPair 321 oHint uHint (321+k)) 448 14 := by
  exact cached_segment 321 oHint uHint 448 14 (by decide) (by decide) (by decide +kernel)


theorem checked : Rows 321 322 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment (append_segment pass048 pass064) (append_segment pass080 pass096))) (append_segment (append_segment pass112 (append_segment pass128 pass144)) (append_segment (append_segment pass160 pass176) (append_segment pass192 pass208)))) (append_segment (append_segment (append_segment pass224 (append_segment pass240 pass256)) (append_segment (append_segment pass272 pass288) (append_segment pass304 pass320))) (append_segment (append_segment (append_segment pass336 pass352) (append_segment pass368 pass384)) (append_segment (append_segment pass400 pass416) (append_segment pass432 pass448)))))

end Row321

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
