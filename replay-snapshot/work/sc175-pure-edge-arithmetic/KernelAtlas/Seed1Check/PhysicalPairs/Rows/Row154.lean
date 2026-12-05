import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row154

private def oHint (j : Nat) : Nat := (if j < 327 then (if j < 319 then (if j < 200 then (if j < 197 then (if j = 196 then 0x4c9cdb1c816da05aee5f99a06b0e2fa9001 else 0) else (if j < 198 then (if j = 197 then 0x4d9d2a58736da34ac27899615aca29aac01 else 0) else (if j = 198 then 0x4e5b2ae4936ea27a266695a07b223da7c01 else 0))) else (if j < 205 then (if j < 201 then (if j = 200 then 0x4f9c3a3c536b648ade8e98a16ab631aa001 else 0) else (if j = 201 then 0x50da6b148c68e33a0678929fdb3251a7401 else 0)) else (if j < 206 then (if j = 205 then 0x4e5b3b447f69e06ade6b989ffb223ca7401 else 0) else (if j = 206 then 0x4f1b9aac6173a28ada639920eaea35a8401 else 0)))) else (if j < 322 then (if j < 320 then (if j = 319 then 0x90f356d78b34625a81364474633211ffcc2 else 0) else (if j < 321 then (if j = 320 then 0x933417d7882925c711cb437432c638ffcb8 else 0) else (if j = 321 then 0x8bf288a76f282565ee004633230235ffcb0 else 0))) else (if j < 325 then (if j < 323 then (if j = 322 then 0x8db2e7b378375ff6da1549f282aa2dffccc else 0) else (if j = 323 then 0x8cf2c7f76b336257b9c34472730228ffcd1 else 0)) else (if j < 326 then (if j = 325 then 0x963587639528237791e63df292524effcee else 0) else (if j = 326 then 0x93b417c79b2ca2f691fe417172365cffceb else 0))))) else (if j < 766 then (if j < 416 then (if j < 328 then (if j = 327 then 0x8cb2f6db803f1af822234bb0626630ffcf6 else 0) else (if j < 331 then (if j = 328 then 0x8e3396ef793e1af8b60546f1428225ffd00 else 0) else (if j = 331 then 0x8eb3b77781319fe7d5f741f0227e46ffd04 else 0))) else (if j < 418 then (if j < 417 then (if j = 416 then 0x9535a6efac2ae087ae0b42f061f667ffcfc else 0) else (if j = 417 then 0x9575e65ba2381be86622457131d245ffd13 else 0)) else (if j < 419 then (if j = 418 then 0x8eb416278b339cead5a74470e2e231ffcef else 0) else (if j = 419 then 0x89b3265772411839a6164bef62ae25ffd02 else 0)))) else (if j < 779 then (if j < 767 then (if j = 766 then 0xae6c50aa92746a19029c65a26daeb500628 else 0) else (if j < 778 then (if j = 767 then 0xafec30829073e9d94e9964a4ad8aaf00618 else 0) else (if j = 778 then 0xac2e103a93812ab8de816461ee0ed5005fe else 0))) else (if j < 781 then (if j < 780 then (if j = 779 then 0xaeec30869573e918e6bb65a4ed8e9600628 else 0) else (if j = 780 then 0xab2d70068985ea68ea8764e3ede6c1035ef else 0)) else (if j < 782 then (if j = 781 then 0xac2d60fe987869c8d28061634dfab800615 else 0) else (if j = 782 then 0xad6cc0b28f7ae908f29661e5eddaa300608 else 0))))))

private def uHint (j : Nat) : Nat := (if j < 464 then (if j < 303 then (if j < 294 then (if j < 274 then (if j < 272 then (if j < 231 then (if j = 229 then 0x80373973ff471ae5f55e6abbb6454faa911 else 0) else (if j = 231 then 0x8035f857ff479e9629596cbab6914fa6916 else 0)) else (if j < 273 then (if j = 272 then 0x8000a53947a889e88fff8d5208fe3737b64 else 0) else (if j = 273 then 0x8002f57179a7043917ff8d5348d6363ef40 else 0))) else (if j < 278 then (if j < 275 then (if j = 274 then 0x800016e56f961745ff858e5308fe343ab40 else 0) else (if j = 275 then 0x80001621649c13b693bd8e5258fe3c36f54 else 0)) else (if j < 282 then (if j = 278 then 0x8000168553931b75d3908d9278f64035b55 else 0) else (if j < 293 then (if j = 282 then 0x800017456e915f6507408d5388fe393bf2e else 0) else (if j = 293 then 0x80001a8240932353d5aaa6273772115d191 else 0))))) else (if j < 298 then (if j < 296 then (if j < 295 then (if j = 294 then 0x80001b0e7499e9f1b155aa68973e075858e else 0) else (if j = 295 then 0x80001aae5a9b2fa258fbabe786f60a575ab else 0)) else (if j < 297 then (if j = 296 then 0x80001aa683a43380eccbabe8d6ca05571a4 else 0) else (if j = 297 then 0x80001a7e95a6f0c2149ba9e89742045559d else 0))) else (if j < 300 then (if j < 299 then (if j = 298 then 0x80001a1a6a9f2813a528a527a77e0d5a199 else 0) else (if j = 299 then 0x80001a5a7496dfc4498da4a867aa115b57f else 0)) else (if j < 301 then (if j = 300 then 0x8000198a4a9ad50689fb9ea777f21d61576 else 0) else (if j < 302 then (if j = 301 then 0x80001a36619568e2e574a4a8272a0e5d997 else 0) else (if j = 302 then 0x80001a56588e1c14a9f1a268079e166017a else 0)))))) else (if j < 337 then (if j < 332 then (if j < 305 then (if j < 304 then (if j = 303 then 0x80001ab25f89e733398ba768372e0f5b992 else 0) else (if j = 304 then 0x80001a8a9e986bb2d4eca929873e0856d8b else 0)) else (if j < 306 then (if j = 305 then 0x8000196e5d951f055dae9ee7d7a21860189 else 0) else (if j = 306 then 0x800018b245a305a98a4e992768422c6615f else 0))) else (if j < 334 then (if j < 333 then (if j = 332 then 0x80001a767d9327442919a868376a0f5798f else 0) else (if j = 333 then 0x8000199e56979e36197ca12727c61a5cd8c else 0)) else (if j < 335 then (if j = 334 then 0x800019a26b8ee6951940a2a7b75a155d198 else 0) else (if j < 336 then (if j = 335 then 0x800019de689295b6c1cfa067d7ee1e5e174 else 0) else (if j = 336 then 0x8000190a5f9dd1c80dce9ca78822235e579 else 0))))) else (if j < 401 then (if j < 399 then (if j < 378 then (if j = 337 then 0x800019da9097a3654113a0a86796205a987 else 0) else (if j = 378 then 0x800018cd4f936875aa408b5649728f665ed else 0)) else (if j < 400 then (if j = 399 then 0x800019fb224ce8763d0cab98a66e1d4a6e8 else 0) else (if j = 400 then 0x8000192f424aad457d0da917d6962c48aec else 0))) else (if j < 458 then (if j < 415 then (if j = 401 then 0x80001a2b3d386a16ecf2ad19265619486ed else 0) else (if j = 415 then 0x803ffc595a88a1353616ce621671d37356a else 0)) else (if j < 462 then (if j = 458 then 0x80001a0d934fa4f77a7fa096f5d5f393a5e else 0) else (if j < 463 then (if j = 462 then 0x800018f9cd502186baee9e5715c5d19966e else 0) else (if j = 463 then 0x80001851cd63dcf703009c5875adb89e26b else 0))))))) else (if j < 502 then (if j < 492 then (if j < 483 then (if j < 478 then (if j < 465 then (if j = 464 then 0x800018bdb05762878eb99d1755f5d99526e else 0) else (if j = 465 then 0x80001885aa5b1f8737049e5715adc298e85 else 0)) else (if j < 480 then (if j = 478 then 0x80001996d3542875f16da65826c62c4b6dc else 0) else (if j = 480 then 0x80001976d755a8a71d1ea818d67a264d2dc else 0))) else (if j < 488 then (if j < 487 then (if j = 483 then 0x8000197ee24228b6e56ca6d8f6ba214a6dd else 0) else (if j = 487 then 0x803ff831ccf85f57a877b259037a3150b5e else 0)) else (if j < 489 then (if j = 488 then 0x803ff89221dfe256e86ab316c3ea474437e else 0) else (if j < 491 then (if j = 489 then 0x803ff931b7df5fa88c72b1d8f3c21d4bb76 else 0) else (if j = 491 then 0x803ff7c9fcd4a5b7d47bacd833ca1e52378 else 0))))) else (if j < 497 then (if j < 494 then (if j < 493 then (if j = 492 then 0x803ff8b610c3a266fcdbae57e4122f49b74 else 0) else (if j = 493 then 0x803ff8b9cec9a3981caab916841e3a40b78 else 0)) else (if j < 495 then (if j = 494 then 0x803ff785acd92347acfaaf19639e1f5834f else 0) else (if j = 495 then 0x803ff6a5dfe2a63730c9b21793aa3952f56 else 0))) else (if j < 499 then (if j < 498 then (if j = 497 then 0x803ff7822ac227a6a0d4b2d5a42e4a45f74 else 0) else (if j = 498 then 0x803ff8116acaa63964b5b3d863e60f50b66 else 0)) else (if j < 500 then (if j = 499 then 0x803ff7d143de233908e9b898a3ba244ff49 else 0) else (if j < 501 then (if j = 500 then 0x803ff659c4c929b7b102add803ca1c5af53 else 0) else (if j = 501 then 0x803ff6e1a7cbe94870ccb85643fe354af62 else 0)))))) else (if j < 614 then (if j < 548 then (if j < 509 then (if j < 508 then (if j = 502 then 0x803ff771a5c2a627813bb597640a374e347 else 0) else (if j = 508 then 0x80001909ae5a9ea7d6c79e17a5c9cc9ae66 else 0)) else (if j < 547 then (if j = 509 then 0x800019457c4f62082acca01635cdd89527f else 0) else (if j = 547 then 0x80001729eaa3a6f7ad6263e599b6169a52c else 0))) else (if j < 550 then (if j < 549 then (if j = 548 then 0x800018dd58a4e616c5c96ce4d99a0899d2c else 0) else (if j = 549 then 0x80001609b8b5e9b7f1566225e9f6219e506 else 0)) else (if j < 551 then (if j = 550 then 0x800015f1f2a76568c56d62a5b9d61f9c51a else 0) else (if j < 553 then (if j = 551 then 0x800017e5eba12248456263e5c9c2039d52c else 0) else (if j = 553 then 0x800019d144a2a13769d06be4d9a5fb9c12e else 0))))) else (if j < 637 then (if j < 616 then (if j < 615 then (if j = 614 then 0x80001aaa61849ba7a53fa662e8c1517c5ca else 0) else (if j = 615 then 0x80001a9a627ddf76bd5ca3e2b8d962795ce else 0)) else (if j < 636 then (if j = 616 then 0x80001a7a3279e257b539a561c8c955775f0 else 0) else (if j = 636 then 0x800018969c835f04a21985a818d12171e50 else 0))) else (if j < 639 then (if j < 638 then (if j = 637 then 0x800018d682939a74f61a8067a9012a76641 else 0) else (if j = 638 then 0x8000190eb773e1d511d789e8b8a92a6d24b else 0)) else (if j < 645 then (if j = 639 then 0x800018769a70632579f68927d8b1346d64e else 0) else (if j < 707 then (if j = 645 then 0x80001952a87b9e24a60c87e838b1276e255 else 0) else (if j = 707 then 0x800017fa89955b847a4d7ee809012277247 else 0))))))))

private theorem pass000 :
    segment (fun k => checkPair 154 oHint uHint (154+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 154 oHint uHint (154+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 154 oHint uHint (154+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 154 oHint uHint (154+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 154 oHint uHint (154+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 154 oHint uHint (154+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 154 oHint uHint (154+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 154 oHint uHint (154+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 154 oHint uHint (154+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 154 oHint uHint (154+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 154 oHint uHint (154+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 154 oHint uHint (154+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 154 oHint uHint (154+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 154 oHint uHint (154+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 154 oHint uHint (154+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 154 oHint uHint (154+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 154 oHint uHint (154+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 154 oHint uHint (154+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 154 oHint uHint (154+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 154 oHint uHint (154+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 154 oHint uHint (154+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 154 oHint uHint (154+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 154 oHint uHint (154+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 154 oHint uHint (154+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 154 oHint uHint (154+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 154 oHint uHint (154+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 154 oHint uHint (154+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 154 oHint uHint (154+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 154 oHint uHint (154+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 154 oHint uHint (154+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 154 oHint uHint (154+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 154 oHint uHint (154+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 154 oHint uHint (154+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 154 oHint uHint (154+k)) 528 16 := by
  decide +kernel


private theorem pass544 :
    segment (fun k => checkPair 154 oHint uHint (154+k)) 544 16 := by
  decide +kernel


private theorem pass560 :
    segment (fun k => checkPair 154 oHint uHint (154+k)) 560 16 := by
  decide +kernel


private theorem pass576 :
    segment (fun k => checkPair 154 oHint uHint (154+k)) 576 16 := by
  decide +kernel


private theorem pass592 :
    segment (fun k => checkPair 154 oHint uHint (154+k)) 592 16 := by
  decide +kernel


private theorem pass608 :
    segment (fun k => checkPair 154 oHint uHint (154+k)) 608 16 := by
  decide +kernel


private theorem pass624 :
    segment (fun k => checkPair 154 oHint uHint (154+k)) 624 5 := by
  decide +kernel


theorem checked : Rows 154 155 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 (append_segment pass048 pass064))) (append_segment (append_segment pass080 pass096) (append_segment pass112 (append_segment pass128 pass144)))) (append_segment (append_segment (append_segment pass160 pass176) (append_segment pass192 (append_segment pass208 pass224))) (append_segment (append_segment pass240 pass256) (append_segment pass272 (append_segment pass288 pass304))))) (append_segment (append_segment (append_segment (append_segment pass320 pass336) (append_segment pass352 (append_segment pass368 pass384))) (append_segment (append_segment pass400 pass416) (append_segment pass432 (append_segment pass448 pass464)))) (append_segment (append_segment (append_segment pass480 pass496) (append_segment pass512 (append_segment pass528 pass544))) (append_segment (append_segment pass560 pass576) (append_segment pass592 (append_segment pass608 pass624))))))

end Row154

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
