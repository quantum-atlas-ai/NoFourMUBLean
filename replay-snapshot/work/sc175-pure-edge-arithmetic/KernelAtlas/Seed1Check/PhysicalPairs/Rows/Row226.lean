import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row226

private def oHint (j : Nat) : Nat := (if j < 482 then (if j < 477 then (if j < 400 then (if j < 399 then (if j = 398 then 0x4956d5dcc4a4b61851c54c5ddffe564358a else 0) else (if j = 399 then 0x4797463cdc97b748a1a5481e2ffe6843582 else 0)) else (if j < 401 then (if j = 400 then 0x47d5f684d5943839058144de9ffe853f17b else 0) else (if j < 402 then (if j = 401 then 0x4ad5769cef87ba28d580415efffe7040194 else 0) else (if j = 402 then 0x4955e5a0c5a575f8b9b84c9e0ffe6b3f581 else 0)))) else (if j < 479 then (if j < 478 then (if j = 477 then 0x4dd4c634c99778980dc944df0ffe44421ab else 0) else (if j = 478 then 0x4a551640b99d77187dbb479f0ffe653fd88 else 0)) else (if j < 480 then (if j = 479 then 0x4f54957ccca0781851c6499e6ffe4a3eda9 else 0) else (if j < 481 then (if j = 480 then 0x4e143630c598b908cd96439ecffe6c3c9a1 else 0) else (if j = 481 then 0x4d1465bca5a8f66819e44ddedffe4340d90 else 0))))) else (if j < 620 then (if j < 484 then (if j < 483 then (if j = 482 then 0x51d25638969d38c855d044e00ffe4e3bda9 else 0) else (if j = 483 then 0x4d93a64cc99278f8b1aa445fdffe673c593 else 0)) else (if j < 485 then (if j = 484 then 0x53d275f8bf9639e82dcb43601ffe403b9bd else 0) else (if j < 486 then (if j = 485 then 0x5012d5749fa9b74895ce4b1f2ffe5d39d99 else 0) else (if j = 486 then 0x5312c578ada43807e1f34c1f7ffe283e9b2 else 0)))) else (if j < 627 then (if j < 624 then (if j = 620 then 0x923164fb80bcc23a518f41f2b00793af181 else 0) else (if j = 624 then 0x9431f46763c1c1eb0d8e427320079eaad7e else 0)) else (if j < 629 then (if j = 627 then 0x9c71038375bb850b4d873db31007b99b5b4 else 0) else (if j < 710 then (if j = 629 then 0x9571d34b44c3c3ac5d7545b21007b2a617f else 0) else (if j = 710 then 0x309e42f757e4053ab16811f98ffcab9990d else 0))))))

private def uHint (j : Nat) : Nat := (if j < 370 then (if j < 289 then (if j < 268 then (if j < 265 then (if j < 264 then (if j = 238 then 0x803ffa1587a8e3d41e149faaf9770946849 else 0) else (if j = 264 then 0x80001cbad3485ff54d8a6af8152e2985948 else 0)) else (if j < 266 then (if j = 265 then 0x803ff4896dac78881935a2a939c2ff44c56 else 0) else (if j < 267 then (if j = 266 then 0x8000198a0f50a448060780a8f7762582960 else 0) else (if j = 267 then 0x8000192ddc5aa587ae2b7a67d7ca2e81175 else 0)))) else (if j < 286 then (if j < 269 then (if j = 268 then 0x80001875d56e63b7fe1a71e7c7ae468357e else 0) else (if j < 271 then (if j = 269 then 0x8000191dec56a3a8721c786877862785978 else 0) else (if j = 271 then 0x800017b9a069a68876456ea577de4f86190 else 0))) else (if j < 287 then (if j = 286 then 0x800016c9c68a6268b60c672677966d8718f else 0) else (if j < 288 then (if j = 287 then 0x8000174d957ba3b8d63866a5e7c65887d9e else 0) else (if j = 288 then 0x8000175de771e3a8be1170a6c772568897d else 0))))) else (if j < 363 then (if j < 356 then (if j < 290 then (if j = 289 then 0x80001755d980e0091a086a67a75e528998c else 0) else (if j < 354 then (if j = 290 then 0x80001911bd68e428b5ed7027f7de378557e else 0) else (if j = 354 then 0x8037ec69e26bd52ab555ffdd065d688b103 else 0))) else (if j < 361 then (if j = 356 then 0x80373d79bb6857a63640ffdce6b56a880fd else 0) else (if j < 362 then (if j = 361 then 0x800019ee7293d09552669ea469a51f55a62 else 0) else (if j = 362 then 0x800018d25b9b56357e4299a5096d2f5a656 else 0)))) else (if j < 367 then (if j < 364 then (if j = 363 then 0x800017729e9297a64a2f9b24c9153b5e64d else 0) else (if j < 365 then (if j = 364 then 0x800019d63ea05454367c9be5a9ad1155665 else 0) else (if j = 365 then 0x800018fa8295550492789f2599691357660 else 0))) else (if j < 368 then (if j = 367 then 0x800019be568f56450e589c25195d2959e58 else 0) else (if j < 369 then (if j = 368 then 0x8000183a6e8f95f616629aa4d92d3b5aa58 else 0) else (if j = 369 then 0x800019923c901535068d9ba5795d2756e63 else 0)))))) else (if j < 492 then (if j < 420 then (if j < 377 then (if j < 371 then (if j = 370 then 0x800019b1f4a05754369f98a669751f55668 else 0) else (if j = 371 then 0x8000187e12a31965026e95a65949325a259 else 0)) else (if j < 389 then (if j = 377 then 0x8000197644969884067c9b65e9651758a64 else 0) else (if j < 395 then (if j = 389 then 0x800018ed2d7d509bb2b3bd9fd8a9278619d else 0) else (if j = 395 then 0x80001899328c943a9e8fb89f29013083da7 else 0)))) else (if j < 488 then (if j < 474 then (if j = 420 then 0x803ff671ed9780e927cc58ecf56ad8b94bd else 0) else (if j < 487 then (if j = 474 then 0x8037c6cdaaee52ba652186173ffd4c65196 else 0) else (if j = 487 then 0x800017e56096e5e7d9f85f5db7ce9d921d1 else 0))) else (if j < 489 then (if j = 488 then 0x800017c9a886e5b7b203655dd7969e931c1 else 0) else (if j < 490 then (if j = 489 then 0x800018b54688276819ee5d5df786a4941d8 else 0) else (if j = 490 then 0x80001699728ce70925fc5e1fc7be9e949ae else 0))))) else (if j < 501 then (if j < 496 then (if j < 493 then (if j = 492 then 0x800018ed74782846fe2a641d174aa791de2 else 0) else (if j < 495 then (if j = 493 then 0x80001729957926889e2b61df87769a949ba else 0) else (if j = 495 then 0x800016d17088a927ea2b621ea7baa8901ba else 0))) else (if j < 497 then (if j = 496 then 0x800016998c8b24f82648625ee7be91919c4 else 0) else (if j < 499 then (if j = 497 then 0x80001719b3742897aa3f671eb76ea6915b5 else 0) else (if j = 499 then 0x800016c93485e7f91a3c5ae007a69a935c7 else 0)))) else (if j < 778 then (if j < 766 then (if j = 501 then 0x800015e17a79e9d92e3b5fa0a79aa6931a2 else 0) else (if j < 767 then (if j = 766 then 0x800018a9874e63a73715906fe6d2405f149 else 0) else (if j = 767 then 0x800018298e59e6569efb916f36da475c154 else 0))) else (if j < 780 then (if j = 778 then 0x800018757649e596575e8ff116ba495954b else 0) else (if j < 781 then (if j = 780 then 0x800017d16c6067d5e72d8e3026be5356962 else 0) else (if j = 781 then 0x800018dd725a62e716ff916f66ca3c5e956 else 0)))))))

private theorem pass000 :
    segment (fun k => checkPair 226 oHint uHint (226+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 226 oHint uHint (226+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 226 oHint uHint (226+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 226 oHint uHint (226+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 226 oHint uHint (226+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 226 oHint uHint (226+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 226 oHint uHint (226+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 226 oHint uHint (226+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 226 oHint uHint (226+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 226 oHint uHint (226+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 226 oHint uHint (226+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 226 oHint uHint (226+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 226 oHint uHint (226+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 226 oHint uHint (226+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 226 oHint uHint (226+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 226 oHint uHint (226+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 226 oHint uHint (226+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 226 oHint uHint (226+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 226 oHint uHint (226+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 226 oHint uHint (226+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 226 oHint uHint (226+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 226 oHint uHint (226+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 226 oHint uHint (226+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 226 oHint uHint (226+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 226 oHint uHint (226+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 226 oHint uHint (226+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 226 oHint uHint (226+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 226 oHint uHint (226+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 226 oHint uHint (226+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 226 oHint uHint (226+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 226 oHint uHint (226+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 226 oHint uHint (226+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 226 oHint uHint (226+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 226 oHint uHint (226+k)) 528 16 := by
  decide +kernel


private theorem pass544 :
    segment (fun k => checkPair 226 oHint uHint (226+k)) 544 13 := by
  decide +kernel


theorem checked : Rows 226 227 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 pass048)) (append_segment (append_segment pass064 pass080) (append_segment pass096 pass112))) (append_segment (append_segment (append_segment pass128 pass144) (append_segment pass160 pass176)) (append_segment (append_segment pass192 pass208) (append_segment pass224 (append_segment pass240 pass256))))) (append_segment (append_segment (append_segment (append_segment pass272 pass288) (append_segment pass304 pass320)) (append_segment (append_segment pass336 pass352) (append_segment pass368 (append_segment pass384 pass400)))) (append_segment (append_segment (append_segment pass416 pass432) (append_segment pass448 pass464)) (append_segment (append_segment pass480 pass496) (append_segment pass512 (append_segment pass528 pass544))))))

end Row226

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
