import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row162

private def oHint (j : Nat) : Nat := (if j < 331 then (if j < 204 then (if j < 199 then (if j < 197 then (if j = 196 then 0x445deb7c5d685f5ba267a05f5b8a22a2c01 else 0) else (if j = 197 then 0x45de3a9c4e67e2bb6e849fa08b321ba5401 else 0)) else (if j < 200 then (if j = 199 then 0x48dc3ab8456be50aa286969fdb8a3da3401 else 0) else (if j < 201 then (if j = 200 then 0x481cea702965e48b7e9c9de08b2627a4801 else 0) else (if j = 201 then 0x47db0b7c6661e2ea9e82979e9bc247a1801 else 0)))) else (if j < 206 then (if j < 205 then (if j = 204 then 0x499beb102264a43b4696985f7b823fa3001 else 0) else (if j = 205 then 0x459bdba459641fcb8e729e9ecbaa32a0801 else 0)) else (if j < 325 then (if j = 206 then 0x475c2aec3a6fe25b6e699e600b662aa2001 else 0) else (if j < 326 then (if j = 325 then 0x9475381b9227e0f69a22343332f24affce7 else 0) else (if j = 326 then 0x9073b86f942ca1057a3e387202da51ffce6 else 0))))) else (if j < 778 then (if j < 417 then (if j < 416 then (if j = 331 then 0x8cb3480f79319d770a313930931a42ffcfd else 0) else (if j = 416 then 0x93751793a42b5e06c24a39b0f29a60ffcf6 else 0)) else (if j < 766 then (if j = 417 then 0x943566f79d39d887aa5f3c31a27244ffd09 else 0) else (if j < 767 then (if j = 766 then 0xae6a216a7d6f68b93e9b68a31ce6ab0064e else 0) else (if j = 767 then 0xaf2a314a7870288982966864ccc2a700641 else 0)))) else (if j < 780 then (if j < 779 then (if j = 778 then 0xacab71127f79e8f9368167e2ad2ac40062f else 0) else (if j = 779 then 0xae6a414e7d7027e912b769652cc6900064e else 0)) else (if j < 781 then (if j = 780 then 0xac2b60be767f68f93e8868245d22b700622 else 0) else (if j < 782 then (if j = 781 then 0xabeb31ba83742879167c65238d26af00641 else 0) else (if j = 782 then 0xacaab17e7876e7b92e9165e5cd069b00637 else 0))))))

private def uHint (j : Nat) : Nat := (if j < 415 then (if j < 303 then (if j < 294 then (if j < 282 then (if j < 279 then (if j < 278 then (if j = 277 then 0x800017216793d4965b9b8b9148ee5d2c37c else 0) else (if j = 278 then 0x800016013c959a85b3d3888f28ea7421fbc else 0)) else (if j < 280 then (if j = 279 then 0x8000167d5e9a1f7523588850b91a6829386 else 0) else (if j = 280 then 0x80001685629c5b35cb618a511922632a37a else 0))) else (if j < 291 then (if j < 284 then (if j = 282 then 0x800016bd5b931ed4eb7b87d048f66928b98 else 0) else (if j = 284 then 0x800016dd68982544e6f18852091e672d75e else 0)) else (if j < 293 then (if j = 291 then 0x800017c9618ee17557018b52b9025c2ff4e else 0) else (if j = 293 then 0x80001a36399363a421aba02507762d559cd else 0)))) else (if j < 298 then (if j < 296 then (if j < 295 then (if j = 294 then 0x80001abe6b99ea220958a466373a2550dce else 0) else (if j = 295 then 0x80001a62519b2fc2a500a56536ea2b4f9ea else 0)) else (if j < 297 then (if j = 296 then 0x80001a567aa433b13cd0a52666ba294f1e7 else 0) else (if j = 297 then 0x80001a2e8ca6f0b268a1a3a6473a264ddda else 0))) else (if j < 300 then (if j < 299 then (if j = 298 then 0x800019ce639f2803f92d9f25677e2c52dd3 else 0) else (if j = 299 then 0x80001a0e6d971fd49d909ea627b62d53dba else 0)) else (if j < 301 then (if j = 300 then 0x80001942459b1556cdf998e548063659db0 else 0) else (if j < 302 then (if j = 301 then 0x800019ea5a95a90335779e65e72a2c565d4 else 0) else (if j = 302 then 0x80001a0e518e5c74f5f19c65c7ae2f589b7 else 0)))))) else (if j < 334 then (if j < 309 then (if j < 305 then (if j < 304 then (if j = 303 then 0x80001a66578a2773858ea165e72e2b545d0 else 0) else (if j = 304 then 0x80001a3a96986ba328f2a2e7373a274f1c9 else 0)) else (if j < 306 then (if j = 305 then 0x8000192657955f25a5b098e5b7ae3358dc2 else 0) else (if j = 306 then 0x8000187241a30659be4993654862415e599 else 0))) else (if j < 332 then (if j < 313 then (if j = 309 then 0x8000168971949b058b838b1098f66928b88 else 0) else (if j = 313 then 0x800855124b8ea33ffc0e7fd868b23a59eba else 0)) else (if j < 333 then (if j = 332 then 0x80001a2e75936744791fa2a6076a2b509ca else 0) else (if j = 333 then 0x8000195a50981e3661809b6517d234561c3 else 0)))) else (if j < 398 then (if j < 336 then (if j < 335 then (if j = 334 then 0x8000195e648f66855d479ca5975e3055dd2 else 0) else (if j = 335 then 0x80001996629315d709d19aa5b80235571ac else 0)) else (if j < 337 then (if j = 336 then 0x800018c6599e11c851d29725783a3b571af else 0) else (if j = 337 then 0x800019928997e3358d1b9ce6b79630571ae else 0))) else (if j < 400 then (if j < 399 then (if j = 398 then 0x8000199acc6426263944a395c6b25d3d71c else 0) else (if j = 399 then 0x800019d32f4be9a5e50ea695769a5d36f35 else 0)) else (if j < 401 then (if j = 400 then 0x800018f75049eeb51d10a35486ca6f3433b else 0) else (if j < 402 then (if j = 401 then 0x800019ff4d35eb66a8f3a795f6825c33f3b else 0) else (if j = 402 then 0x8000187ee25f2996155aa11576e65f3ab25 else 0))))))) else (if j < 548 then (if j < 480 then (if j < 464 then (if j < 462 then (if j < 458 then (if j = 415 then 0x803ffc995d8c5fa56604cedef68de86a9a2 else 0) else (if j = 458 then 0x800019fd8f4de5e776809c9575de1a8ae7f else 0)) else (if j < 463 then (if j = 462 then 0x800018e9c84da286c2f09a1575c9fc9168e else 0) else (if j = 463 then 0x80001845c861ddf7070097d6e5b1e396a88 else 0))) else (if j < 477 then (if j < 465 then (if j = 464 then 0x800018adab5523778ebd9915c5f6048d68c else 0) else (if j = 465 then 0x80001875a458a09737089a1575a9ee91aa2 else 0)) else (if j < 478 then (if j = 477 then 0x80001a7ab253a416fd58a55676965a3cf15 else 0) else (if j = 478 then 0x8000196edb5329b59975a19516f26938f24 else 0)))) else (if j < 502 then (if j < 492 then (if j < 483 then (if j = 480 then 0x8000194adf54a9e6d920a355d6a2633a724 else 0) else (if j = 483 then 0x80001952ec3faa169973a255f6e65f37727 else 0)) else (if j < 497 then (if j = 492 then 0x803ff8da2cbfe266d0d0a495443672377c3 else 0) else (if j = 497 then 0x803ff7ae46bea7867ccaa95324528a337c2 else 0))) else (if j < 509 then (if j < 508 then (if j = 502 then 0x803ff79dc7bf65f7492eac14942a7a39ba1 else 0) else (if j = 508 then 0x800018f9aa589fa7d2c8999625d1f692a84 else 0)) else (if j < 532 then (if j = 509 then 0x8000192d794ce31822d19c14a5ca028d69e else 0) else (if j < 547 then (if j = 532 then 0x800014666fa56a48c50d5123da3a7780d7b else 0) else (if j = 547 then 0x800016ae0ea127b7d15258233a2a578118a else 0)))))) else (if j < 637 then (if j < 553 then (if j < 550 then (if j < 549 then (if j = 548 then 0x8000184978a36706e9ba61624a064a8098b else 0) else (if j = 549 then 0x80001599ddb32a58014956238a66608416a else 0)) else (if j < 551 then (if j = 550 then 0x8000158a17a3e5f8d96257a34a3e5b82d7c else 0) else (if j = 551 then 0x800017720e9e6318695158236a324385189 else 0))) else (if j < 631 then (if j < 630 then (if j = 553 then 0x8000194562a0a23791c161627a123885185 else 0) else (if j = 630 then 0x803ff6023c8ba791ef1f73d7c98e990d790 else 0)) else (if j < 632 then (if j = 631 then 0x803ff862175c7034424d695999fe991276e else 0) else (if j < 636 then (if j = 632 then 0x803ea2365ca71d45eb1f8356794a7b007c6 else 0) else (if j = 636 then 0x8000187a95855e24ce247de698f14a6da65 else 0))))) else (if j < 645 then (if j < 642 then (if j < 638 then (if j = 637 then 0x800018b67b959975162977e629315272257 else 0) else (if j = 638 then 0x800018f6b175610541df82a728bd5269261 else 0)) else (if j < 644 then (if j = 642 then 0x800018826d8c5a9526517ae5e909556ee66 else 0) else (if j = 644 then 0x800018ce5c9cd54516687565793d5972661 else 0))) else (if j < 708 then (if j < 707 then (if j = 645 then 0x80001936a17d9d34d21780e6e8cd4c6ba64 else 0) else (if j = 707 then 0x800017de82975a849a5c766699354a72a5d else 0)) else (if j < 709 then (if j = 708 then 0x8000182659a991f55a876c65c9896179248 else 0) else (if j < 742 then (if j = 709 then 0x800017464a9bd8b57a8c726599556175e50 else 0) else (if j = 742 then 0x800016be4d989b365e585deb7a25856da14 else 0))))))))

private theorem pass000 :
    segment (fun k => checkPair 162 oHint uHint (162+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 162 oHint uHint (162+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 162 oHint uHint (162+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 162 oHint uHint (162+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 162 oHint uHint (162+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 162 oHint uHint (162+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 162 oHint uHint (162+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 162 oHint uHint (162+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 162 oHint uHint (162+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 162 oHint uHint (162+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 162 oHint uHint (162+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 162 oHint uHint (162+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 162 oHint uHint (162+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 162 oHint uHint (162+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 162 oHint uHint (162+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 162 oHint uHint (162+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 162 oHint uHint (162+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 162 oHint uHint (162+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 162 oHint uHint (162+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 162 oHint uHint (162+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 162 oHint uHint (162+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 162 oHint uHint (162+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 162 oHint uHint (162+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 162 oHint uHint (162+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 162 oHint uHint (162+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 162 oHint uHint (162+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 162 oHint uHint (162+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 162 oHint uHint (162+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 162 oHint uHint (162+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 162 oHint uHint (162+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 162 oHint uHint (162+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 162 oHint uHint (162+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 162 oHint uHint (162+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 162 oHint uHint (162+k)) 528 16 := by
  decide +kernel


private theorem pass544 :
    segment (fun k => checkPair 162 oHint uHint (162+k)) 544 16 := by
  decide +kernel


private theorem pass560 :
    segment (fun k => checkPair 162 oHint uHint (162+k)) 560 16 := by
  decide +kernel


private theorem pass576 :
    segment (fun k => checkPair 162 oHint uHint (162+k)) 576 16 := by
  decide +kernel


private theorem pass592 :
    segment (fun k => checkPair 162 oHint uHint (162+k)) 592 16 := by
  decide +kernel


private theorem pass608 :
    segment (fun k => checkPair 162 oHint uHint (162+k)) 608 13 := by
  decide +kernel


theorem checked : Rows 162 163 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 pass048)) (append_segment (append_segment pass064 pass080) (append_segment pass096 (append_segment pass112 pass128)))) (append_segment (append_segment (append_segment pass144 pass160) (append_segment pass176 (append_segment pass192 pass208))) (append_segment (append_segment pass224 pass240) (append_segment pass256 (append_segment pass272 pass288))))) (append_segment (append_segment (append_segment (append_segment pass304 pass320) (append_segment pass336 (append_segment pass352 pass368))) (append_segment (append_segment pass384 pass400) (append_segment pass416 (append_segment pass432 pass448)))) (append_segment (append_segment (append_segment pass464 pass480) (append_segment pass496 (append_segment pass512 pass528))) (append_segment (append_segment pass544 pass560) (append_segment pass576 (append_segment pass592 pass608))))))

end Row162

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
