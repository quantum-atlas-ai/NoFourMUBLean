import KernelAtlas.Seed1Check.PhysicalPairs.ThresholdBridge

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row304

private def oHint (j : Nat) : Nat := (if j < 469 then (if j < 388 then (if j < 385 then (if j < 329 then (if j = 315 then 0xae6d068fbd4c2bb63d1752ad556c3d91bff else 0) else (if j < 384 then (if j = 329 then 0x9d70177f704a1db60a1d692c84d0747b7ff else 0) else (if j = 384 then 0x4235e4000193221ec6f05f4c7fdd428168c else 0))) else (if j < 386 then (if j = 385 then 0x413604441295211eb6db588b8ffd5280aa2 else 0) else (if j < 387 then (if j = 386 then 0x39b583383f8b607f370363c99ffd3b81aa7 else 0) else (if j = 387 then 0x3cb574043f91203ea6e0604acffd378329f else 0)))) else (if j < 466 then (if j < 420 then (if j = 388 then 0x3cb643e8018d235e8709624c4fa5287e6b9 else 0) else (if j < 421 then (if j = 420 then 0x7073b943282e5578d238b4a71370c2487ff else 0) else (if j = 421 then 0x7632b8db373112389a7ca4e843d0d4493ff else 0))) else (if j < 467 then (if j = 466 then 0x3cb293c847969f6e9edf620b4ffd6e78a81 else 0) else (if j < 468 then (if j = 467 then 0x39b4b3c40194a29e6f055e4bbff14f732c4 else 0) else (if j = 468 then 0x3cb474440197e29deef9608d3ff936776a8 else 0))))) else (if j < 475 then (if j < 472 then (if j < 470 then (if j = 469 then 0x39f4240c3495e0ee1aed5d4b6ffd4d75ac1 else 0) else (if j < 471 then (if j = 470 then 0x3472f308618d5f8efb0563c8effd63756bb else 0) else (if j = 471 then 0x3571d334828f5e8ec2ee68c93ffd5979e99 else 0))) else (if j < 473 then (if j = 472 then 0x34b773ac048de3ce0b2a5e4b3ffd0377307 else 0) else (if j < 474 then (if j = 473 then 0x35b3d3002790a1cec71b69cb0ffd3476aaa else 0) else (if j = 474 then 0x347483784890215de71b678b4ffd0b77ed3 else 0)))) else (if j < 661 then (if j < 476 then (if j = 475 then 0x30b2425c6e8d20be7f2f6d49affd2b746c6 else 0) else (if j < 659 then (if j = 476 then 0x343263483e97216dc31e648b6ffd396dad9 else 0) else (if j = 659 then 0x8c7c90c09c91237c87a119d8bffd39bd5de else 0))) else (if j < 663 then (if j = 661 then 0x867d902caf92232c4bc31d18fffd11b421b else 0) else (if j < 669 then (if j = 663 then 0x97ffd0d07186a67db77513d8dffcf4dd1bb else 0) else (if j = 669 then 0x8b3ee054b68d651cdb821dd96ffcf0c59ee else 0))))))

private def uHint (j : Nat) : Nat := (if j < 541 then (if j < 434 then (if j < 362 then (if j < 360 then (if j = 345 then 0x803ff6a2d061dbbc6121ac5ad72d5468edf else 0) else (if j < 361 then (if j = 360 then 0x800015f6d294d2fa5d926ce9294d8898977 else 0) else (if j = 361 then 0x800016d6979252a9f5bf6aa859418f9a583 else 0))) else (if j < 366 then (if j < 363 then (if j = 362 then 0x800015f6909a169a21936ee8395d7a9bd7b else 0) else (if j = 363 then 0x800014d6c69856aab9847128e9557a9b16c else 0)) else (if j < 368 then (if j = 366 then 0x8000163eab9094bab5876fe829457f9d973 else 0) else (if j = 368 then 0x80001592969255ca51c86de89931899bd75 else 0)))) else (if j < 537 then (if j < 460 then (if j = 434 then 0x803ceffca6819867bde1fb1d35b28c2a1a1 else 0) else (if j < 463 then (if j = 460 then 0x800015f26997d479721a65e82935bf7d9e0 else 0) else (if j = 463 then 0x800016aa899d11a826376567b989e5761cc else 0))) else (if j < 539 then (if j < 538 then (if j = 537 then 0x803ffc41fc57d2454f21572ed749a5b6967 else 0) else (if j = 538 then 0x803ffaedd04ada95634a5bae878582bbd5b else 0)) else (if j < 540 then (if j = 539 then 0x803ffb59946719c4f7235faf171577b9172 else 0) else (if j = 540 then 0x803ffbc9f260986486f55cad56e58fbe976 else 0))))) else (if j < 559 then (if j < 555 then (if j < 542 then (if j = 541 then 0x803ffa3d62595cb60f5c616f378575ba14d else 0) else (if j < 554 then (if j = 542 then 0x803ff9d5c15ba004f32160ad87555ebfd77 else 0) else (if j = 554 then 0x803ffada294ad6b5e314552de7a19fb8168 else 0))) else (if j < 557 then (if j < 556 then (if j = 555 then 0x803ffb32325c56c55ad1576cb731a5bad7c else 0) else (if j = 556 then 0x803ff90dd6485f76174a5c6e47e965ba965 else 0)) else (if j < 558 then (if j = 557 then 0x803ffa9dea4bda460b1b5d2ca749a4c2146 else 0) else (if j = 558 then 0x803ffa01ed5f5df546e65f6c47197fc1575 else 0)))) else (if j < 631 then (if j < 576 then (if j < 561 then (if j = 559 then 0x803ff8adc75020b68722616c678d7ec2150 else 0) else (if j = 561 then 0x803ffa29c257d9267f265b6e97a593b5d58 else 0)) else (if j < 630 then (if j = 576 then 0x800015f6c86f6c47a55a6a2b76babf6d173 else 0) else (if j = 630 then 0x800016fdf463ef45866b5aa435b6ce939ca else 0))) else (if j < 760 then (if j < 632 then (if j = 631 then 0x800018ade33a7557b9c9592475c2d3969b7 else 0) else (if j = 632 then 0x80001482047329682a6d58e445e6e8911b3 else 0)) else (if j < 780 then (if j = 760 then 0x800014da3c7ba44ddce95fdf78b639ba13d else 0) else (if j = 780 then 0x800017755a88a2d5b30f6f1b594a469c182 else 0))))))

private theorem pass000 :
    segment (fun k => checkPair 304 oHint uHint (304+k)) 0 16 := by
  exact threshold_segment 304 oHint uHint 0 16 (by decide) (by decide) (by decide +kernel)


private theorem pass016 :
    segment (fun k => checkPair 304 oHint uHint (304+k)) 16 16 := by
  exact threshold_segment 304 oHint uHint 16 16 (by decide) (by decide) (by decide +kernel)


private theorem pass032 :
    segment (fun k => checkPair 304 oHint uHint (304+k)) 32 16 := by
  exact threshold_segment 304 oHint uHint 32 16 (by decide) (by decide) (by decide +kernel)


private theorem pass048 :
    segment (fun k => checkPair 304 oHint uHint (304+k)) 48 16 := by
  exact threshold_segment 304 oHint uHint 48 16 (by decide) (by decide) (by decide +kernel)


private theorem pass064 :
    segment (fun k => checkPair 304 oHint uHint (304+k)) 64 16 := by
  exact threshold_segment 304 oHint uHint 64 16 (by decide) (by decide) (by decide +kernel)


private theorem pass080 :
    segment (fun k => checkPair 304 oHint uHint (304+k)) 80 16 := by
  exact threshold_segment 304 oHint uHint 80 16 (by decide) (by decide) (by decide +kernel)


private theorem pass096 :
    segment (fun k => checkPair 304 oHint uHint (304+k)) 96 16 := by
  exact threshold_segment 304 oHint uHint 96 16 (by decide) (by decide) (by decide +kernel)


private theorem pass112 :
    segment (fun k => checkPair 304 oHint uHint (304+k)) 112 16 := by
  exact threshold_segment 304 oHint uHint 112 16 (by decide) (by decide) (by decide +kernel)


private theorem pass128 :
    segment (fun k => checkPair 304 oHint uHint (304+k)) 128 16 := by
  exact threshold_segment 304 oHint uHint 128 16 (by decide) (by decide) (by decide +kernel)


private theorem pass144 :
    segment (fun k => checkPair 304 oHint uHint (304+k)) 144 16 := by
  exact threshold_segment 304 oHint uHint 144 16 (by decide) (by decide) (by decide +kernel)


private theorem pass160 :
    segment (fun k => checkPair 304 oHint uHint (304+k)) 160 16 := by
  exact threshold_segment 304 oHint uHint 160 16 (by decide) (by decide) (by decide +kernel)


private theorem pass176 :
    segment (fun k => checkPair 304 oHint uHint (304+k)) 176 16 := by
  exact threshold_segment 304 oHint uHint 176 16 (by decide) (by decide) (by decide +kernel)


private theorem pass192 :
    segment (fun k => checkPair 304 oHint uHint (304+k)) 192 16 := by
  exact threshold_segment 304 oHint uHint 192 16 (by decide) (by decide) (by decide +kernel)


private theorem pass208 :
    segment (fun k => checkPair 304 oHint uHint (304+k)) 208 16 := by
  exact threshold_segment 304 oHint uHint 208 16 (by decide) (by decide) (by decide +kernel)


private theorem pass224 :
    segment (fun k => checkPair 304 oHint uHint (304+k)) 224 16 := by
  exact threshold_segment 304 oHint uHint 224 16 (by decide) (by decide) (by decide +kernel)


private theorem pass240 :
    segment (fun k => checkPair 304 oHint uHint (304+k)) 240 16 := by
  exact threshold_segment 304 oHint uHint 240 16 (by decide) (by decide) (by decide +kernel)


private theorem pass256 :
    segment (fun k => checkPair 304 oHint uHint (304+k)) 256 16 := by
  exact threshold_segment 304 oHint uHint 256 16 (by decide) (by decide) (by decide +kernel)


private theorem pass272 :
    segment (fun k => checkPair 304 oHint uHint (304+k)) 272 16 := by
  exact threshold_segment 304 oHint uHint 272 16 (by decide) (by decide) (by decide +kernel)


private theorem pass288 :
    segment (fun k => checkPair 304 oHint uHint (304+k)) 288 16 := by
  exact threshold_segment 304 oHint uHint 288 16 (by decide) (by decide) (by decide +kernel)


private theorem pass304 :
    segment (fun k => checkPair 304 oHint uHint (304+k)) 304 16 := by
  exact threshold_segment 304 oHint uHint 304 16 (by decide) (by decide) (by decide +kernel)


private theorem pass320 :
    segment (fun k => checkPair 304 oHint uHint (304+k)) 320 16 := by
  exact threshold_segment 304 oHint uHint 320 16 (by decide) (by decide) (by decide +kernel)


private theorem pass336 :
    segment (fun k => checkPair 304 oHint uHint (304+k)) 336 16 := by
  exact threshold_segment 304 oHint uHint 336 16 (by decide) (by decide) (by decide +kernel)


private theorem pass352 :
    segment (fun k => checkPair 304 oHint uHint (304+k)) 352 16 := by
  exact threshold_segment 304 oHint uHint 352 16 (by decide) (by decide) (by decide +kernel)


private theorem pass368 :
    segment (fun k => checkPair 304 oHint uHint (304+k)) 368 16 := by
  exact threshold_segment 304 oHint uHint 368 16 (by decide) (by decide) (by decide +kernel)


private theorem pass384 :
    segment (fun k => checkPair 304 oHint uHint (304+k)) 384 16 := by
  exact threshold_segment 304 oHint uHint 384 16 (by decide) (by decide) (by decide +kernel)


private theorem pass400 :
    segment (fun k => checkPair 304 oHint uHint (304+k)) 400 16 := by
  exact threshold_segment 304 oHint uHint 400 16 (by decide) (by decide) (by decide +kernel)


private theorem pass416 :
    segment (fun k => checkPair 304 oHint uHint (304+k)) 416 16 := by
  exact threshold_segment 304 oHint uHint 416 16 (by decide) (by decide) (by decide +kernel)


private theorem pass432 :
    segment (fun k => checkPair 304 oHint uHint (304+k)) 432 16 := by
  exact threshold_segment 304 oHint uHint 432 16 (by decide) (by decide) (by decide +kernel)


private theorem pass448 :
    segment (fun k => checkPair 304 oHint uHint (304+k)) 448 16 := by
  exact threshold_segment 304 oHint uHint 448 16 (by decide) (by decide) (by decide +kernel)


private theorem pass464 :
    segment (fun k => checkPair 304 oHint uHint (304+k)) 464 15 := by
  exact threshold_segment 304 oHint uHint 464 15 (by decide) (by decide) (by decide +kernel)


theorem checked : Rows 304 305 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment (append_segment pass048 pass064) (append_segment pass080 pass096))) (append_segment (append_segment (append_segment pass112 pass128) (append_segment pass144 pass160)) (append_segment (append_segment pass176 pass192) (append_segment pass208 pass224)))) (append_segment (append_segment (append_segment pass240 (append_segment pass256 pass272)) (append_segment (append_segment pass288 pass304) (append_segment pass320 pass336))) (append_segment (append_segment (append_segment pass352 pass368) (append_segment pass384 pass400)) (append_segment (append_segment pass416 pass432) (append_segment pass448 pass464)))))

end Row304

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
