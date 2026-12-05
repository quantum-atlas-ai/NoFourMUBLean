import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row157

private def oHint (j : Nat) : Nat := (if j < 331 then (if j < 204 then (if j < 199 then (if j < 197 then (if j = 196 then 0x479d4b7c686a607b0a659b1eab7a35a6801 else 0) else (if j = 197 then 0x48dd8aac5a6a23bad2819a5fcb2631a8c01 else 0)) else (if j < 200 then (if j = 199 then 0x4c1b7ab8526e65fa1282929f1b7651a6001 else 0) else (if j < 201 then (if j = 200 then 0x4b1c5a803968653ae699991fdb123ba8401 else 0) else (if j = 201 then 0x4b5a6b747364e409fa8192ddeba65ba5801 else 0)))) else (if j < 206 then (if j < 205 then (if j = 204 then 0x4d1b4b14316764faaa9493deeb6651a6c01 else 0) else (if j = 205 then 0x491b4ba4656660daee72999e2b9244a4c01 else 0)) else (if j < 325 then (if j = 206 then 0x4a9b9af44771e32ae267995f5b623da4c01 else 0) else (if j < 326 then (if j = 325 then 0x9b76d7b3a629a1a68a1d3cf4311a59ffd1a else 0) else (if j = 326 then 0x98753817a82e2255662d4032c0fe6affd19 else 0))))) else (if j < 767 then (if j < 417 then (if j < 416 then (if j = 331 then 0x9374b7b387339e671e214071416254ffd2f else 0) else (if j = 416 then 0x9b76d707ba2d5f16da3a417190ba77ffd2c else 0)) else (if j < 572 then (if j = 417 then 0x9c371657b13d18f7ca574432709655ffd43 else 0) else (if j < 766 then (if j = 572 then 0xc4df5dc7ff24e00488d6c7b6051eb3370b2 else 0) else (if j = 766 then 0xae6881a68e67676972a46e21fcbe8a00675 else 0)))) else (if j < 780 then (if j < 778 then (if j = 767 then 0xafe8419a876626d9aeaa6e23ec8a800066d else 0) else (if j < 779 then (if j = 778 then 0xad29715e926f676972906de1bcee9b0065e else 0) else (if j = 779 then 0xaf6891968a67e64942c76e245c9a7000672 else 0))) else (if j < 781 then (if j = 780 then 0xada9111e887366e976a06e63acd28900656 else 0) else (if j < 782 then (if j = 781 then 0xad6921fe946a26a94e8f6ba2ccde870066d else 0) else (if j = 782 then 0xae6891ce876ce5b95ea86ce4fcae7300665 else 0))))))

private def uHint (j : Nat) : Nat := (if j < 460 then (if j < 304 then (if j < 296 then (if j < 284 then (if j < 280 then (if j < 279 then (if j = 277 then 0x80001731679293e63baf958e8816502e7ba else 0) else (if j = 279 then 0x8000168960991f34ff6492cde83a592bbc6 else 0)) else (if j < 282 then (if j = 280 then 0x80001689649b5aa5b771944e5846542cbb9 else 0) else (if j = 282 then 0x800016d55d919ea4bf8892cd680a5a2b3d9 else 0))) else (if j < 294 then (if j < 293 then (if j = 284 then 0x800016ed6c96a554c6f891cf6852592fb98 else 0) else (if j = 293 then 0x80001a5e2992a6339da9a92385de285a615 else 0)) else (if j < 295 then (if j = 294 then 0x80001ad65b9a6c819155ad64958a225661a else 0) else (if j = 295 then 0x80001a723f9c323248f8aee375262955e38 else 0)))) else (if j < 300 then (if j < 298 then (if j < 297 then (if j = 296 then 0x80001a526aa5f600e8c7ae64a4de2856636 else 0) else (if j = 297 then 0x80001a327fa833421493ace4a56a2255227 else 0)) else (if j < 299 then (if j = 298 then 0x800019e2569f2a939123a863f5c6265921c else 0) else (if j = 299 then 0x80001a2e61962234258da764d61e26595ff else 0))) else (if j < 302 then (if j < 301 then (if j = 300 then 0x800019763998d7e63dfba1e426822e5f1f0 else 0) else (if j = 301 then 0x800019fe4c956b72c573a724757e295c61b else 0)) else (if j < 303 then (if j = 302 then 0x80001a3a438cdee469f3a524862e295d1f9 else 0) else (if j = 303 then 0x80001a7e4889e9a31d8caa24658e2959a17 else 0))))) else (if j < 336 then (if j < 332 then (if j < 309 then (if j < 305 then (if j = 304 then 0x80001a3e8a98ade2dce8ab65a5822456611 else 0) else (if j = 305 then 0x800019424d93e19535aca164861a2c5ee02 else 0)) else (if j < 313 then (if j = 309 then 0x8000169971939a956794958dc8225a2a3c9 else 0) else (if j = 313 then 0x8009a5164f8d231ffc128457b7de2c65ec3 else 0))) else (if j < 334 then (if j < 333 then (if j = 332 then 0x80001a42679329942516ab2495ce2756a0f else 0) else (if j = 333 then 0x8000197a4596a0b5fd78a423e6462d5c202 else 0)) else (if j < 335 then (if j = 334 then 0x8000196a598ea9050d3ca52455c22c5ce12 else 0) else (if j = 335 then 0x800019be5690d85691cfa324a6922d5c5e9 else 0)))) else (if j < 402 then (if j < 398 then (if j < 337 then (if j = 336 then 0x800018e6519bd3f7f5cc9f6486be315dde9 else 0) else (if j = 337 then 0x800019967f9724e56514a226064a2c5d5e1 else 0)) else (if j < 399 then (if j = 398 then 0x800019d6d56525c64528b45385064740771 else 0) else (if j = 399 then 0x80001a133c4ba965fceeb81324ca433b38e else 0))) else (if j < 458 then (if j < 415 then (if j = 402 then 0x800018a2ed5fe9762142b1d32542473d77c else 0) else (if j = 415 then 0x803ffca96d8f5fb531eed41d0531e5741de else 0)) else (if j < 459 then (if j = 458 then 0x80001a35834a26274696a5d2f48e12946b7 else 0) else (if j = 459 then 0x800018adc55da0a73ac39f54e4b5f19aaac else 0)))))) else (if j < 509 then (if j < 479 then (if j < 464 then (if j < 462 then (if j < 461 then (if j = 460 then 0x800017bdb6629ec79efd9e94749ddf9b6c7 else 0) else (if j = 461 then 0x800018f98b6321377ebaa1d4a489f397abb else 0)) else (if j < 463 then (if j = 462 then 0x80001919bc4aa2969706a2d2f475f89a2c9 else 0) else (if j = 463 then 0x80001865bb5f1dd6e71ba0549459df9f6c1 else 0))) else (if j < 477 then (if j < 465 then (if j = 464 then 0x800018d9a05223776ad2a21334a9fc956c9 else 0) else (if j = 465 then 0x8000189d9856a077171ca2d2f451e899ae1 else 0)) else (if j < 478 then (if j = 477 then 0x80001acab8536397213cb59454fa443fb67 else 0) else (if j = 478 then 0x800019a6e2532995a15db292d54a513bf7a else 0)))) else (if j < 483 then (if j < 481 then (if j < 480 then (if j = 479 then 0x800019c6b15de377b13ab2d505123b42760 else 0) else (if j = 480 then 0x80001986e75429e70100b453a4ea4b3df7a else 0)) else (if j < 482 then (if j = 481 then 0x800019a277666476619fad94159a4a42b51 else 0) else (if j = 482 then 0x800019ea6f58e656e58eaed425764e40f57 else 0))) else (if j < 485 then (if j < 484 then (if j = 483 then 0x80001982f53d6a06bd5cb313c542453a77b else 0) else (if j = 484 then 0x80001a4a944e2367d96cb1d5453e3d41756 else 0)) else (if j < 508 then (if j = 485 then 0x800018868563a7f6c594ac93e5a24b40b5b else 0) else (if j = 508 then 0x800019219e55df87b2e0a293b47def9bebe else 0))))) else (if j < 631 then (if j < 549 then (if j < 547 then (if j < 532 then (if j = 509 then 0x8000195d6d4ae30802e4a552147df9956de else 0) else (if j = 532 then 0x800014ca57a0aa28b5266122792a5e8459f else 0)) else (if j < 548 then (if j = 547 then 0x8000171df59c6787b96d6861c9163f82db5 else 0) else (if j = 548 then 0x800018b5669e66c6d9cf71a0d8f632815ba else 0))) else (if j < 551 then (if j < 550 then (if j = 549 then 0x80001605c7ae2a27f16166a219464786d93 else 0) else (if j = 550 then 0x800015f5ff9f25e8c1796761d92e4484da5 else 0)) else (if j < 630 then (if j = 551 then 0x800017e1f199e308417068a1d9262c859b5 else 0) else (if j = 630 then 0x803ff5663a9524d1ab5e8253a8ea73073ff else 0)))) else (if j < 645 then (if j < 636 then (if j < 632 then (if j = 631 then 0x803ff84a115caee45e677715d94a750efd2 else 0) else (if j = 632 then 0x803b31da54ae99e68f2c8fd398ba4c05bff else 0)) else (if j < 644 then (if j = 636 then 0x8000189e92811f14d21d88a558154d6be89 else 0) else (if j = 644 then 0x800018f25c979695126081a458655a6f683 else 0))) else (if j < 708 then (if j < 707 then (if j = 645 then 0x800019569e79de24d2128ae5b8054f68e87 else 0) else (if j = 707 then 0x8000180681929ba49e5281e568554c70a7e else 0)) else (if j < 758 then (if j = 708 then 0x8000185257a41365567c78a4d8c56375a64 else 0) else (if j = 758 then 0x800016a28fa755e5f2516d28f8f1806fe48 else 0)))))))

private theorem pass000 :
    segment (fun k => checkPair 157 oHint uHint (157+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 157 oHint uHint (157+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 157 oHint uHint (157+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 157 oHint uHint (157+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 157 oHint uHint (157+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 157 oHint uHint (157+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 157 oHint uHint (157+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 157 oHint uHint (157+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 157 oHint uHint (157+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 157 oHint uHint (157+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 157 oHint uHint (157+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 157 oHint uHint (157+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 157 oHint uHint (157+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 157 oHint uHint (157+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 157 oHint uHint (157+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 157 oHint uHint (157+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 157 oHint uHint (157+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 157 oHint uHint (157+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 157 oHint uHint (157+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 157 oHint uHint (157+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 157 oHint uHint (157+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 157 oHint uHint (157+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 157 oHint uHint (157+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 157 oHint uHint (157+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 157 oHint uHint (157+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 157 oHint uHint (157+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 157 oHint uHint (157+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 157 oHint uHint (157+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 157 oHint uHint (157+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 157 oHint uHint (157+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 157 oHint uHint (157+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 157 oHint uHint (157+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 157 oHint uHint (157+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 157 oHint uHint (157+k)) 528 16 := by
  decide +kernel


private theorem pass544 :
    segment (fun k => checkPair 157 oHint uHint (157+k)) 544 16 := by
  decide +kernel


private theorem pass560 :
    segment (fun k => checkPair 157 oHint uHint (157+k)) 560 16 := by
  decide +kernel


private theorem pass576 :
    segment (fun k => checkPair 157 oHint uHint (157+k)) 576 16 := by
  decide +kernel


private theorem pass592 :
    segment (fun k => checkPair 157 oHint uHint (157+k)) 592 16 := by
  decide +kernel


private theorem pass608 :
    segment (fun k => checkPair 157 oHint uHint (157+k)) 608 16 := by
  decide +kernel


private theorem pass624 :
    segment (fun k => checkPair 157 oHint uHint (157+k)) 624 2 := by
  decide +kernel


theorem checked : Rows 157 158 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 (append_segment pass048 pass064))) (append_segment (append_segment pass080 pass096) (append_segment pass112 (append_segment pass128 pass144)))) (append_segment (append_segment (append_segment pass160 pass176) (append_segment pass192 (append_segment pass208 pass224))) (append_segment (append_segment pass240 pass256) (append_segment pass272 (append_segment pass288 pass304))))) (append_segment (append_segment (append_segment (append_segment pass320 pass336) (append_segment pass352 (append_segment pass368 pass384))) (append_segment (append_segment pass400 pass416) (append_segment pass432 (append_segment pass448 pass464)))) (append_segment (append_segment (append_segment pass480 pass496) (append_segment pass512 (append_segment pass528 pass544))) (append_segment (append_segment pass560 pass576) (append_segment pass592 (append_segment pass608 pass624))))))

end Row157

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
