import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row168

private def oHint (j : Nat) : Nat := (if j < 693 then (if j < 600 then (if j < 527 then (if j < 524 then (if j < 523 then (if j = 522 then 0x43b1fffcfa9e8733cb225ea76748ab7abb2 else 0) else (if j = 523 then 0x43704ffcf69549c39f2e66a4e728ae79bc1 else 0)) else (if j < 525 then (if j = 524 then 0x3e2e2ffcd89a8c13432551aa46d0b085ba5 else 0) else (if j < 526 then (if j = 525 then 0x44319ffd439e0293db2360626818c876fb7 else 0) else (if j = 526 then 0x456fcffd2e9e09c2e70067227810c37f382 else 0)))) else (if j < 529 then (if j < 528 then (if j = 527 then 0x44ef9ffcd39b89543b1669e3a80cb575799 else 0) else (if j = 528 then 0x45b04ffd1d9988b38b0c71dff834b9773a0 else 0)) else (if j < 530 then (if j = 529 then 0x426dbffcd49a4ea34303686517a0a97ff85 else 0) else (if j < 599 then (if j = 530 then 0x40ac9ffce2968ca3c70565e3c7d8b37cf98 else 0) else (if j = 599 then 0x45f17ffd39a04453df066d1f68f0c673f8d else 0))))) else (if j < 605 then (if j < 602 then (if j < 601 then (if j = 600 then 0x422daffd0e9e48d3930359e4c830cd8037c else 0) else (if j = 601 then 0x436efffd0d9d0af36af1722018a4b07a37e else 0)) else (if j < 603 then (if j = 602 then 0x432f4ffd539d05139301675ee8c0d47a790 else 0) else (if j < 604 then (if j = 603 then 0x3fedcffd179908f3faf76cdf98bcb777f97 else 0) else (if j = 604 then 0x426f6ffd5ba0c4f38eed6a5e494cd17b36c else 0)))) else (if j < 689 then (if j < 606 then (if j = 605 then 0x402bcffd0999ce4302e868225840b382776 else 0) else (if j < 607 then (if j = 606 then 0x40ac7ffd119e8b4366e362a258d0c280b61 else 0) else (if j = 607 then 0x3b2dbffd329f0ab312e06e1dd93ca47e388 else 0))) else (if j < 690 then (if j = 689 then 0x7f039f8ca062960e0d17ffc874d97dde553 else 0) else (if j < 692 then (if j = 690 then 0x85c4effc905e192d3d1cf38e74199cdad3f else 0) else (if j = 692 then 0x92064ffcb153da1d211dfe4da3b9bed6927 else 0)))))) else (if j < 703 then (if j < 698 then (if j < 695 then (if j < 694 then (if j = 693 then 0x8d87bf388e5d9a3d5939ffccc4819fcb54b else 0) else (if j = 694 then 0x9189be3cab659a7d1945ffce047da3bcd6e else 0)) else (if j < 696 then (if j = 695 then 0x9589feb4c05fdb9cc92cffcf53a9b6c1964 else 0) else (if j < 697 then (if j = 696 then 0x92472ed0bc5c195d553affcd546db2c7942 else 0) else (if j = 697 then 0x91871ef4d54a5a3d9141ffcbe4edb9cd91a else 0)))) else (if j < 700 then (if j < 699 then (if j = 698 then 0x944a2e80af565aed3960ffcce525b0bd945 else 0) else (if j = 699 then 0x9a898f7c88501c8d0d52ffcff44dc3c1526 else 0)) else (if j < 701 then (if j = 700 then 0x99cc3ea0ad5b5cbc9d4effcf3445c0b815b else 0) else (if j < 702 then (if j = 701 then 0x9acc3e9c875cdd0cc95effd05479b9b215b else 0) else (if j = 702 then 0x9dcb5e60e1569bacb948ffcfd411d1b914a else 0))))) else (if j < 745 then (if j < 705 then (if j < 704 then (if j = 703 then 0x9ecaef74a94d9dbca541ffd1c365cdc0939 else 0) else (if j = 704 then 0x9dcdae08dc5d1d1c6146ffd083e1c9b1170 else 0)) else (if j < 706 then (if j = 705 then 0xa30d6ef8c6489e0c795effd0c41dddb6135 else 0) else (if j < 712 then (if j = 706 then 0xa34f6eacb9519ecc295fffd12435d6aa55d else 0) else (if j = 712 then 0x3f9675fbff3492084e885c65a744c796b4a else 0)))) else (if j < 748 then (if j < 746 then (if j = 745 then 0xa54eaeb0dd481efc5555ffd243b5dbb114c else 0) else (if j < 747 then (if j = 746 then 0xa74ffdfd0d481fac5d44ffd37361d9ab964 else 0) else (if j = 747 then 0xaa108f24ef32a09c3d66ffd2342de6aa53d else 0))) else (if j < 749 then (if j = 748 then 0xa7517dfd2042e09c1549ffd203e5dca656b else 0) else (if j < 774 then (if j = 749 then 0xaa921d7d5536a0fc7548ffd363cddaa4164 else 0) else (if j = 774 then 0x3a58074fff24527722b639eca77ce59134f else 0)))))))

private def uHint (j : Nat) : Nat := (if j < 380 then (if j < 285 then (if j < 272 then (if j < 267 then (if j < 206 then (if j = 195 then 0x80001bda2f5260a55235a4a93405ea61a6a else 0) else (if j < 266 then (if j = 206 then 0x803ff456998bd8ec5178e68ea6d1826e688 else 0) else (if j = 266 then 0x80001dce3a4c5fd4fdeab3a8f3c5d45ce6a else 0))) else (if j < 269 then (if j < 268 then (if j = 267 then 0x80001df20b4ca1349610b4a833a9da5ca73 else 0) else (if j = 268 then 0x80001dd61f57dfc495eeb5a8e381d25de70 else 0)) else (if j < 271 then (if j = 269 then 0x80001dd61f455fc57601b3a913a9d65ba72 else 0) else (if j = 271 then 0x80001c71f44c62e58631a7682405f16026e else 0)))) else (if j < 278 then (if j < 275 then (if j < 274 then (if j = 272 then 0x80001865b982db44e72d36aff812416ea29 else 0) else (if j = 274 then 0x80001979bb76694222eb3232179e5a6aa31 else 0)) else (if j < 277 then (if j = 275 then 0x800018d1d275e6a3c2c43431e7aa546ce25 else 0) else (if j = 277 then 0x80001985cb72e714069238f107ae536c622 else 0))) else (if j < 280 then (if j < 279 then (if j = 278 then 0x80001949a66d2f823ec8303287966767a33 else 0) else (if j = 279 then 0x80001969b2803521be342a31d7f2666c62f else 0)) else (if j < 283 then (if j = 280 then 0x80001929cf806ff3cdf32ff0a8165570222 else 0) else (if j = 283 then 0x800019add86eb1121e6a2fb357526e6ae26 else 0))))) else (if j < 355 then (if j < 309 then (if j < 290 then (if j = 285 then 0x800019c59d8a3c80a5de25b167ee846ae30 else 0) else (if j < 291 then (if j = 290 then 0x80001ea2094f605545bebb28b371cc5b672 else 0) else (if j = 291 then 0x80001a018f7935a2661b2f70e7e26e6a62d else 0))) else (if j < 312 then (if j < 310 then (if j = 309 then 0x800018ddf26d6fb416203272a7865f6d61c else 0) else (if j = 310 then 0x800018fdf875f693b59f2cb277aa6c6f219 else 0)) else (if j < 353 then (if j = 312 then 0x80001935ca83b833c16b2e6fb85e616ea20 else 0) else (if j = 353 then 0x800434a2a78af24b6c011c76d87df79d19e else 0)))) else (if j < 359 then (if j < 357 then (if j < 356 then (if j = 355 then 0x800014668695eb8c1c4906fd77d9d5a41b7 else 0) else (if j = 356 then 0x800015866f8caf89949e0e7af801e8a09b5 else 0)) else (if j < 358 then (if j = 357 then 0x8000154e669821d9098903be47b1cca39c9 else 0) else (if j = 358 then 0x800013f2ab88ad3c504c09fdb7bddda29ac else 0))) else (if j < 374 then (if j < 372 then (if j = 359 then 0x8000156a3389ab186980127a77e9d3a0dc5 else 0) else (if j = 372 then 0x80001632378badd5f5b30ff9e831e59ddc2 else 0)) else (if j < 379 then (if j = 374 then 0x800014fe6b8aaac7ad95097d27d9d9a0dbc else 0) else (if j = 379 then 0x803c28fd165edbaffd782d7b7245b3e19c6 else 0)))))) else (if j < 405 then (if j < 392 then (if j < 383 then (if j < 381 then (if j = 380 then 0x803d68e556499fcffd532e7b2261a9e19c7 else 0) else (if j < 382 then (if j = 381 then 0x803f09054955e11fd51b21fff17da6e91cc else 0) else (if j = 382 then 0x803d789551605f6ffd162dfb5241a7e05d7 else 0))) else (if j < 390 then (if j < 389 then (if j = 383 then 0x803ff8618e4aa4afccf6283d61fd97e6dd2 else 0) else (if j = 389 then 0x803be881245e599ffdac3178e2c1b2e41b7 else 0)) else (if j < 391 then (if j = 390 then 0x803ca8814a4820affd7033b78341a5e09be else 0) else (if j = 391 then 0x803ed7ed6358dedffd54237dd1e1a5ee9ba else 0)))) else (if j < 396 then (if j < 394 then (if j < 393 then (if j = 392 then 0x803e173d415ede8ffd8e263b029da2f05ab else 0) else (if j = 393 then 0x803f4809484764fffd4e233cb28598ee5b1 else 0)) else (if j < 395 then (if j = 394 then 0x803bb8ed0b585f9ffd6334782319aadc5c7 else 0) else (if j = 395 then 0x803cf845026d9c9ffd6f297be249a7e8dbe else 0))) else (if j < 403 then (if j < 397 then (if j = 396 then 0x803ca7fd5f5e5d5ffd56333862d5a8e15c8 else 0) else (if j = 397 then 0x803f27e55c4025effd5038f853058ee15be else 0)) else (if j < 404 then (if j = 403 then 0x803b97f5b456571ffd7d31df0931b8fa95f else 0) else (if j = 404 then 0x803a7835da51d7affd4e339d0981c7f456e else 0))))) else (if j < 452 then (if j < 412 then (if j < 409 then (if j = 405 then 0x803ad811c062101ffdaf2cdfe949caf6160 else 0) else (if j < 410 then (if j = 409 then 0x803ab8c9a256537ffd97305f596dc4f3564 else 0) else (if j = 410 then 0x803988ddc851147ffd6f34dce9c5d1ec172 else 0))) else (if j < 441 then (if j < 414 then (if j = 412 then 0x803b888981694b9ffe0028e24941c6f6153 else 0) else (if j = 414 then 0x803bc835716ad2bffdab31a03921b6f7d62 else 0)) else (if j < 448 then (if j = 441 then 0x80001626078e5ec84e3a11bb1789c0a1de1 else 0) else (if j = 448 then 0x8000149e34c15488b62f52a2cb218d7fa37 else 0)))) else (if j < 671 then (if j < 465 then (if j < 457 then (if j = 452 then 0x80001729fd85a5051e8c12b9e7b9d49d1e7 else 0) else (if j = 457 then 0x800014d658b89657924854e2fb058c7c63f else 0)) else (if j < 618 then (if j = 465 then 0x803814e5fe6658c693ff565d374d847bb8f else 0) else (if j = 618 then 0x803ffc05dc9f180731546fcdad098f9fe1d else 0))) else (if j < 737 then (if j < 726 then (if j = 671 then 0x800017e1cc85b14735479f09ca3e4b7c61b else 0) else (if j = 726 then 0x800014f1b2bb59fb39b2482e9795b4b7589 else 0)) else (if j < 738 then (if j = 737 then 0x8000150622b215dbdd7d42af97d9a5ba581 else 0) else (if j = 738 then 0x8000149a6d9a977bd992482d97e1a7b998b else 0)))))))

private theorem pass000 :
    segment (fun k => checkPair 168 oHint uHint (168+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 168 oHint uHint (168+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 168 oHint uHint (168+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 168 oHint uHint (168+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 168 oHint uHint (168+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 168 oHint uHint (168+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 168 oHint uHint (168+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 168 oHint uHint (168+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 168 oHint uHint (168+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 168 oHint uHint (168+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 168 oHint uHint (168+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 168 oHint uHint (168+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 168 oHint uHint (168+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 168 oHint uHint (168+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 168 oHint uHint (168+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 168 oHint uHint (168+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 168 oHint uHint (168+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 168 oHint uHint (168+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 168 oHint uHint (168+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 168 oHint uHint (168+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 168 oHint uHint (168+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 168 oHint uHint (168+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 168 oHint uHint (168+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 168 oHint uHint (168+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 168 oHint uHint (168+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 168 oHint uHint (168+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 168 oHint uHint (168+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 168 oHint uHint (168+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 168 oHint uHint (168+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 168 oHint uHint (168+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 168 oHint uHint (168+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 168 oHint uHint (168+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 168 oHint uHint (168+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 168 oHint uHint (168+k)) 528 16 := by
  decide +kernel


private theorem pass544 :
    segment (fun k => checkPair 168 oHint uHint (168+k)) 544 16 := by
  decide +kernel


private theorem pass560 :
    segment (fun k => checkPair 168 oHint uHint (168+k)) 560 16 := by
  decide +kernel


private theorem pass576 :
    segment (fun k => checkPair 168 oHint uHint (168+k)) 576 16 := by
  decide +kernel


private theorem pass592 :
    segment (fun k => checkPair 168 oHint uHint (168+k)) 592 16 := by
  decide +kernel


private theorem pass608 :
    segment (fun k => checkPair 168 oHint uHint (168+k)) 608 7 := by
  decide +kernel


theorem checked : Rows 168 169 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 pass048)) (append_segment (append_segment pass064 pass080) (append_segment pass096 (append_segment pass112 pass128)))) (append_segment (append_segment (append_segment pass144 pass160) (append_segment pass176 (append_segment pass192 pass208))) (append_segment (append_segment pass224 pass240) (append_segment pass256 (append_segment pass272 pass288))))) (append_segment (append_segment (append_segment (append_segment pass304 pass320) (append_segment pass336 (append_segment pass352 pass368))) (append_segment (append_segment pass384 pass400) (append_segment pass416 (append_segment pass432 pass448)))) (append_segment (append_segment (append_segment pass464 pass480) (append_segment pass496 (append_segment pass512 pass528))) (append_segment (append_segment pass544 pass560) (append_segment pass576 (append_segment pass592 pass608))))))

end Row168

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
