import KernelAtlas.Seed1Check.PhysicalPairs.CachedBridge

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row315

private def oHint (j : Nat) : Nat := (if j < 583 then (if j < 442 then (if j < 372 then (if j < 357 then (if j < 356 then (if j = 337 then 0x532bc51aac668348ffff7139149edf5c526 else 0) else (if j = 356 then 0xade59969b07e165ffc9eaad6f860a5c5e1a else 0)) else (if j < 358 then (if j = 357 then 0xaca5294dac7d99cffc72a8d5389ccab823b else 0) else (if j < 359 then (if j = 358 then 0xa7e468a9d07d18fffc86a31568d0c7b0268 else 0) else (if j = 359 then 0xb1275971937a186ffca8ab17886c6bd7dff else 0)))) else (if j < 374 then (if j < 373 then (if j = 372 then 0xb3e839dd8377560ffccdb59728387ed4de0 else 0) else (if j = 373 then 0xb367f9e17779591ffc9fb456a8309fce1e4 else 0)) else (if j < 375 then (if j = 374 then 0xafa7996d9e76573ffcbfac56189893cda06 else 0) else (if j < 441 then (if j = 375 then 0xb22779c9927915fffcbdb5d5386cb7c6df0 else 0) else (if j = 441 then 0xb1e6d99d937c993ffc85ad96487489cfe06 else 0))))) else (if j < 453 then (if j < 450 then (if j < 449 then (if j = 442 then 0xb3e719ed867a1b1ffc6aaa553890a6d51e6 else 0) else (if j = 449 then 0xb669fa2d507697effcd0c2563800cccf18d else 0)) else (if j < 451 then (if j = 450 then 0xb427a9e5867a57cffc9fb394e87caacf5e1 else 0) else (if j < 452 then (if j = 451 then 0xb729ca415376198ffcb1b8d6a8249edd598 else 0) else (if j = 452 then 0xb5e8ca057178166ffcccbe16382c92d05cc else 0)))) else (if j < 576 then (if j < 454 then (if j = 453 then 0xb42a29dd6273978ffce5bd1688389ccf9c0 else 0) else (if j < 455 then (if j = 454 then 0xb528fa11737756fffcc0b8d46874cdcedb2 else 0) else (if j = 455 then 0xb8eaea89477517cffcccbe95a828cce0d52 else 0))) else (if j < 579 then (if j = 576 then 0x3c12527f2884c7895b4b14fe396c01c1a7b else 0) else (if j < 581 then (if j = 579 then 0x42944273228c4809cb12157a99cc01c7e82 else 0) else (if j = 581 then 0x3c5182ab378f015a5b290bfd39b001c16a0 else 0)))))) else (if j < 700 then (if j < 652 then (if j < 648 then (if j < 647 then (if j = 583 then 0x4193827b319800bb1eee0c39ea1401c7aa1 else 0) else (if j = 647 then 0x44920287138488d9c3311cbac98401b8aaf else 0)) else (if j < 649 then (if j = 648 then 0x4993e25b118c88da3afd1b77f9d801c16aa else 0) else (if j < 651 then (if j = 649 then 0x4790d2af128cc01a6f6619bae94024b4eb4 else 0) else (if j = 651 then 0x46d3827b0e9d4afa069f10b85a2001d267c else 0)))) else (if j < 655 then (if j < 653 then (if j = 652 then 0x4a56f24ef69991b98a8316b56a9801da654 else 0) else (if j < 654 then (if j = 653 then 0x4754f2571aa144fb728e0d366a9001d0297 else 0) else (if j = 654 then 0x468fe2172198001acb36113bb96407c2eaa else 0))) else (if j < 656 then (if j = 655 then 0x54d4b386db96801b63032af3e93894aea8b else 0) else (if j < 657 then (if j = 656 then 0x4e53f1bf01a4001c96c819f52a0430bfeab else 0) else (if j = 657 then 0x58149382d1a0801c22b52ab2095ca2ae695 else 0))))) else (if j < 712 then (if j < 704 then (if j < 703 then (if j = 700 then 0x7f6a4dd0b16c5e4922004c67398001e3678 else 0) else (if j = 703 then 0x81eacba974575d1a29ef482a090401fa223 else 0)) else (if j < 705 then (if j = 704 then 0x7e2abddd0a5b1e78d5fa49a9095401e8a60 else 0) else (if j < 706 then (if j = 705 then 0x816a4de4f65a5d591e0e51a7894001d9699 else 0) else (if j = 706 then 0x81280ffc6e652007562a6223993855a730b else 0)))) else (if j < 747 then (if j < 745 then (if j = 712 then 0x819669a21a3fa12706af8fa05553ff8d031 else 0) else (if j < 746 then (if j = 745 then 0x7feacd696045de4949fc49aa491401ec64f else 0) else (if j = 746 then 0x7f29ba5e40415f09cdc744ad18b448ffdb9 else 0))) else (if j < 748 then (if j = 747 then 0x82e79ffcbb4c2077962a66a3c8f07ca0efd else 0) else (if j < 749 then (if j = 748 then 0x7dab1e51c624e1c899d43fad890411ffdec else 0) else (if j = 749 then 0x7da767aee145dfb9e9ac48ed5874bbffd3b else 0)))))))

private def uHint (j : Nat) : Nat := (if j < 443 then (if j < 409 then (if j < 406 then (if j < 404 then (if j = 403 then 0x8010b812255f2cf7d1976a2816c9a4ffc8f else 0) else (if j < 405 then (if j = 404 then 0x801088963e632be781726c28d695b9ffc72 else 0) else (if j = 405 then 0x800f087a37656a17ad8a6b68d6adadffc7c else 0))) else (if j < 407 then (if j = 406 then 0x800f28fe4f6969c73d626da99679c0ffc61 else 0) else (if j < 408 then (if j = 407 then 0x801028622f686b87917b6ae8a6adaaffc83 else 0) else (if j = 408 then 0x800f68422266ea27b1a469e856d59affc91 else 0)))) else (if j < 412 then (if j < 410 then (if j = 409 then 0x800ff8a624602ac7e58c6c6846bda6ffc85 else 0) else (if j < 411 then (if j = 410 then 0x800ed9264762aa87855b6fe8e671bbffc69 else 0) else (if j = 411 then 0x800e58fe3468682799836da8e6a1a9ffc77 else 0))) else (if j < 415 then (if j < 414 then (if j = 412 then 0x800e38921c64687805a76b6836d597ffc92 else 0) else (if j = 414 then 0x800e685a1066aaf821876b67c6bd93ffca2 else 0)) else (if j < 440 then (if j = 415 then 0x800a892e3767ed377d2a7327f6319effc98 else 0) else (if j = 440 then 0x802994595b96db9ad6c6562a776621ffc0b else 0))))) else (if j < 460 then (if j < 447 then (if j < 444 then (if j = 443 then 0x8035e78fc85a5ce452184b3f16615ffe801 else 0) else (if j < 445 then (if j = 444 then 0x80365757bd63daf4d60a4a3ff62971f880c else 0) else (if j = 445 then 0x803657cfcd5c1a544629487fb6595bffc03 else 0))) else (if j < 457 then (if j < 456 then (if j = 447 then 0x8036c777d1571ad5260f497ff66163fa408 else 0) else (if j = 456 then 0x80369763d75cd6b56a2a483ff6616df840b else 0)) else (if j < 459 then (if j = 457 then 0x8034d6a3be6999d4b23a4ebde64190f6001 else 0) else (if j = 459 then 0x8005377e5c65eab4f64754ef854ee9e0001 else 0)))) else (if j < 504 then (if j < 461 then (if j = 460 then 0x8007468a3e67a9d5ce74556e15a2f2ddc01 else 0) else (if j < 477 then (if j = 461 then 0x8006178a2e69eab55a49572e356af8dd401 else 0) else (if j = 477 then 0x802e8c11776fda28c1efa024f68a52cf401 else 0))) else (if j < 541 then (if j < 506 then (if j = 504 then 0x8035777bcd555945821c497f16995afdc01 else 0) else (if j = 506 then 0x803426fbc2625bd42a3c507c867d82f9001 else 0)) else (if j < 615 then (if j = 541 then 0x802ec76118bfa656c5f86565ea0ecdb1401 else 0) else (if j = 615 then 0x800018fe906927d3f61864add5d976c8994 else 0))))))

private theorem pass000 :
    segment (fun k => checkPair 315 oHint uHint (315+k)) 0 16 := by
  exact cached_segment 315 oHint uHint 0 16 (by decide) (by decide) (by decide +kernel)


private theorem pass016 :
    segment (fun k => checkPair 315 oHint uHint (315+k)) 16 16 := by
  exact cached_segment 315 oHint uHint 16 16 (by decide) (by decide) (by decide +kernel)


private theorem pass032 :
    segment (fun k => checkPair 315 oHint uHint (315+k)) 32 16 := by
  exact cached_segment 315 oHint uHint 32 16 (by decide) (by decide) (by decide +kernel)


private theorem pass048 :
    segment (fun k => checkPair 315 oHint uHint (315+k)) 48 16 := by
  exact cached_segment 315 oHint uHint 48 16 (by decide) (by decide) (by decide +kernel)


private theorem pass064 :
    segment (fun k => checkPair 315 oHint uHint (315+k)) 64 16 := by
  exact cached_segment 315 oHint uHint 64 16 (by decide) (by decide) (by decide +kernel)


private theorem pass080 :
    segment (fun k => checkPair 315 oHint uHint (315+k)) 80 16 := by
  exact cached_segment 315 oHint uHint 80 16 (by decide) (by decide) (by decide +kernel)


private theorem pass096 :
    segment (fun k => checkPair 315 oHint uHint (315+k)) 96 16 := by
  exact cached_segment 315 oHint uHint 96 16 (by decide) (by decide) (by decide +kernel)


private theorem pass112 :
    segment (fun k => checkPair 315 oHint uHint (315+k)) 112 16 := by
  exact cached_segment 315 oHint uHint 112 16 (by decide) (by decide) (by decide +kernel)


private theorem pass128 :
    segment (fun k => checkPair 315 oHint uHint (315+k)) 128 16 := by
  exact cached_segment 315 oHint uHint 128 16 (by decide) (by decide) (by decide +kernel)


private theorem pass144 :
    segment (fun k => checkPair 315 oHint uHint (315+k)) 144 16 := by
  exact cached_segment 315 oHint uHint 144 16 (by decide) (by decide) (by decide +kernel)


private theorem pass160 :
    segment (fun k => checkPair 315 oHint uHint (315+k)) 160 16 := by
  exact cached_segment 315 oHint uHint 160 16 (by decide) (by decide) (by decide +kernel)


private theorem pass176 :
    segment (fun k => checkPair 315 oHint uHint (315+k)) 176 16 := by
  exact cached_segment 315 oHint uHint 176 16 (by decide) (by decide) (by decide +kernel)


private theorem pass192 :
    segment (fun k => checkPair 315 oHint uHint (315+k)) 192 16 := by
  exact cached_segment 315 oHint uHint 192 16 (by decide) (by decide) (by decide +kernel)


private theorem pass208 :
    segment (fun k => checkPair 315 oHint uHint (315+k)) 208 16 := by
  exact cached_segment 315 oHint uHint 208 16 (by decide) (by decide) (by decide +kernel)


private theorem pass224 :
    segment (fun k => checkPair 315 oHint uHint (315+k)) 224 16 := by
  exact cached_segment 315 oHint uHint 224 16 (by decide) (by decide) (by decide +kernel)


private theorem pass240 :
    segment (fun k => checkPair 315 oHint uHint (315+k)) 240 16 := by
  exact cached_segment 315 oHint uHint 240 16 (by decide) (by decide) (by decide +kernel)


private theorem pass256 :
    segment (fun k => checkPair 315 oHint uHint (315+k)) 256 16 := by
  exact cached_segment 315 oHint uHint 256 16 (by decide) (by decide) (by decide +kernel)


private theorem pass272 :
    segment (fun k => checkPair 315 oHint uHint (315+k)) 272 16 := by
  exact cached_segment 315 oHint uHint 272 16 (by decide) (by decide) (by decide +kernel)


private theorem pass288 :
    segment (fun k => checkPair 315 oHint uHint (315+k)) 288 16 := by
  exact cached_segment 315 oHint uHint 288 16 (by decide) (by decide) (by decide +kernel)


private theorem pass304 :
    segment (fun k => checkPair 315 oHint uHint (315+k)) 304 16 := by
  exact cached_segment 315 oHint uHint 304 16 (by decide) (by decide) (by decide +kernel)


private theorem pass320 :
    segment (fun k => checkPair 315 oHint uHint (315+k)) 320 16 := by
  exact cached_segment 315 oHint uHint 320 16 (by decide) (by decide) (by decide +kernel)


private theorem pass336 :
    segment (fun k => checkPair 315 oHint uHint (315+k)) 336 16 := by
  exact cached_segment 315 oHint uHint 336 16 (by decide) (by decide) (by decide +kernel)


private theorem pass352 :
    segment (fun k => checkPair 315 oHint uHint (315+k)) 352 16 := by
  exact cached_segment 315 oHint uHint 352 16 (by decide) (by decide) (by decide +kernel)


private theorem pass368 :
    segment (fun k => checkPair 315 oHint uHint (315+k)) 368 16 := by
  exact cached_segment 315 oHint uHint 368 16 (by decide) (by decide) (by decide +kernel)


private theorem pass384 :
    segment (fun k => checkPair 315 oHint uHint (315+k)) 384 16 := by
  exact cached_segment 315 oHint uHint 384 16 (by decide) (by decide) (by decide +kernel)


private theorem pass400 :
    segment (fun k => checkPair 315 oHint uHint (315+k)) 400 16 := by
  exact cached_segment 315 oHint uHint 400 16 (by decide) (by decide) (by decide +kernel)


private theorem pass416 :
    segment (fun k => checkPair 315 oHint uHint (315+k)) 416 16 := by
  exact cached_segment 315 oHint uHint 416 16 (by decide) (by decide) (by decide +kernel)


private theorem pass432 :
    segment (fun k => checkPair 315 oHint uHint (315+k)) 432 16 := by
  exact cached_segment 315 oHint uHint 432 16 (by decide) (by decide) (by decide +kernel)


private theorem pass448 :
    segment (fun k => checkPair 315 oHint uHint (315+k)) 448 16 := by
  exact cached_segment 315 oHint uHint 448 16 (by decide) (by decide) (by decide +kernel)


private theorem pass464 :
    segment (fun k => checkPair 315 oHint uHint (315+k)) 464 4 := by
  exact cached_segment 315 oHint uHint 464 4 (by decide) (by decide) (by decide +kernel)


theorem checked : Rows 315 316 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment (append_segment pass048 pass064) (append_segment pass080 pass096))) (append_segment (append_segment (append_segment pass112 pass128) (append_segment pass144 pass160)) (append_segment (append_segment pass176 pass192) (append_segment pass208 pass224)))) (append_segment (append_segment (append_segment pass240 (append_segment pass256 pass272)) (append_segment (append_segment pass288 pass304) (append_segment pass320 pass336))) (append_segment (append_segment (append_segment pass352 pass368) (append_segment pass384 pass400)) (append_segment (append_segment pass416 pass432) (append_segment pass448 pass464)))))

end Row315

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
