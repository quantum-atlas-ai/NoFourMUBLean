import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row152

private def oHint (j : Nat) : Nat := (if j < 327 then (if j < 319 then (if j < 201 then (if j < 198 then (if j < 197 then (if j = 196 then 0x505dbabcad68debb3e619ea209f21ab3c01 else 0) else (if j = 197 then 0x511dda109e69217b16789da2f9be16b4c01 else 0)) else (if j < 200 then (if j = 198 then 0x521c3a94bd6920ba7e6c9a2249fe25b3c01 else 0) else (if j = 200 then 0x52dcc9f07f67e2eb228a9ca2f9c220b3001 else 0))) else (if j < 206 then (if j < 205 then (if j = 201 then 0x53db8ac4b463e19a5e7897e16a2639b2001 else 0) else (if j = 205 then 0x519c3ae0ac64deeb326b9e219a0a26b1c01 else 0)) else (if j < 316 then (if j = 206 then 0x515cba6c906ca08b36689f2299d619b3001 else 0) else (if j = 316 then 0x8630e8ef3332283699a94732b3a22effc93 else 0)))) else (if j < 323 then (if j < 321 then (if j < 320 then (if j = 319 then 0x8c72d7276534646a45364233037a28ffcb8 else 0) else (if j = 320 then 0x8f33780f5d2a27c711c24072631a51ffcb2 else 0)) else (if j < 322 then (if j = 321 then 0x8931e8c7462a66e625f343b1333e51ffcaf else 0) else (if j = 322 then 0x8a3257f34f3821b6d21047b0b2ee46ffcc8 else 0))) else (if j < 325 then (if j < 324 then (if j = 323 then 0x8972482f4233e447a5c141f0d34640ffccd else 0) else (if j = 324 then 0x8932972b49401d586e084a70b30a31ffccf else 0)) else (if j < 326 then (if j = 325 then 0x917537af6927e5a755eb3a3102ba64ffce8 else 0) else (if j = 326 then 0x8fb3b7ff712d24d68dfa3defb28a73ffce8 else 0))))) else (if j < 421 then (if j < 416 then (if j < 330 then (if j < 328 then (if j = 327 then 0x88f2a7335a3e9ca7ea29492ed2aa47ffcf2 else 0) else (if j = 328 then 0x89f35747523d5ca85a15442fd2ce3affcfa else 0)) else (if j < 331 then (if j = 330 then 0x863286334d4ad5db0dea4bf0832217ffce4 else 0) else (if j = 331 then 0x8ab377bb5830e1c7a9fd3eae92ce5cffd01 else 0))) else (if j < 418 then (if j < 417 then (if j = 416 then 0x90f577438329e287760f3f2ec2567dffcf8 else 0) else (if j = 417 then 0x90b5e6c37a369d97f636416fc2325affd0d else 0)) else (if j < 419 then (if j = 418 then 0x8a74567f6b311e3a85bc40eff31e43ffceb else 0) else (if j = 419 then 0x85b316b74e3f19995229492e22e639ffcfe else 0)))) else (if j < 779 then (if j < 767 then (if j < 766 then (if j = 421 then 0x9777b50f9141592c8584342c41ca97ffd5b else 0) else (if j = 766 then 0xb16ee0069873ec08a2ba5724ae76c0099dd else 0)) else (if j < 778 then (if j = 767 then 0xb12e90069474eb98faaa5766de16b70ddc7 else 0) else (if j = 778 then 0xab3010069383ac585e8a57e37e86d8129ab else 0))) else (if j < 781 then (if j < 780 then (if j = 779 then 0xb16e70069a732a788ed958a7be16990bddc else 0) else (if j = 780 then 0xa86f00068588eba86e8859e59e1abf1959a else 0)) else (if j < 782 then (if j = 781 then 0xb130a006aa772bd886a54fa65f0acc069bc else 0) else (if j = 782 then 0xb02f6006987b6a98aeaf52a92e82ae0cda9 else 0))))))

private def uHint (j : Nat) : Nat := (if j < 415 then (if j < 303 then (if j < 296 then (if j < 282 then (if j < 274 then (if j = 272 then 0x8000152553a80a4893f282117926584bf1d else 0) else (if j < 278 then (if j = 274 then 0x800016dd7b9557f5ff728452c916504eaf8 else 0) else (if j = 278 then 0x8000168160925c15d37a8392391a5b49f0c else 0))) else (if j < 294 then (if j < 293 then (if j = 282 then 0x800017417990dfd5073084533916554f2e8 else 0) else (if j = 293 then 0x80001a4a3693220431c19ca6d7563070159 else 0)) else (if j < 295 then (if j = 294 then 0x80001ada6998e8e1fd70a0e80716286c157 else 0) else (if j = 295 then 0x80001a7e4e99eed29516a226c6d22c6b176 else 0)))) else (if j < 299 then (if j < 297 then (if j = 296 then 0x80001a7278a2b2f120e5a1e8069a2a6b56f else 0) else (if j < 298 then (if j = 297 then 0x80001a4a87a5afe24cba9fe7d71e2768d68 else 0) else (if j = 298 then 0x800019e25d9e66d3f1489b6707622e6d163 else 0))) else (if j < 301 then (if j < 300 then (if j = 299 then 0x80001a2a69969e449daa9ae8078e306e547 else 0) else (if j = 300 then 0x8000194e3f9b9316fa16956747da3a7413b else 0)) else (if j < 302 then (if j = 301 then 0x80001a025794e7f32d8b9b6797062f70562 else 0) else (if j = 302 then 0x80001a224f8e9a950a069927c77e3372d41 else 0))))) else (if j < 335 then (if j < 306 then (if j < 304 then (if j = 303 then 0x80001a82568966537da19e67b7062e6ed5b else 0) else (if j < 305 then (if j = 304 then 0x80001a5a93972af309089f68e716296a556 else 0) else (if j = 305 then 0x8000193a52951dc5a9c795a777863672153 else 0))) else (if j < 333 then (if j < 332 then (if j = 306 then 0x800018763aa4c33a12688fe7682e4778d21 else 0) else (if j = 332 then 0x80001a4a7092265465369ee7b74e2d6a55c else 0)) else (if j < 334 then (if j = 333 then 0x8000196e49979cd6619a97e6c7b2366ed58 else 0) else (if j = 334 then 0x800019765f8ea5c54d5a9967373e326f166 else 0)))) else (if j < 378 then (if j < 336 then (if j = 335 then 0x800019ae5d9313e71deb9727a7da397093c else 0) else (if j < 337 then (if j = 336 then 0x800018da519e50085def936758123e70942 else 0) else (if j = 337 then 0x800019ae849722956d3099e8078a3266968 else 0))) else (if j < 400 then (if j < 399 then (if j = 378 then 0x8000190d4d8b68d5fe378456a90aa985d84 else 0) else (if j = 399 then 0x800019cf095368b6151f9c974702495b6a4 else 0)) else (if j < 401 then (if j = 400 then 0x8000191728512d255d2099d6472e5959aa9 else 0) else (if j = 401 then 0x800019fb21406a16c1079dd7c6ee4659ea7 else 0)))))) else (if j < 495 then (if j < 488 then (if j < 463 then (if j < 458 then (if j = 415 then 0x803ffbe95588e1c50a35c5e285fe0b86d1a else 0) else (if j < 462 then (if j = 458 then 0x80001a21994ca51792799c1585c21a9d63b else 0) else (if j = 462 then 0x80001911d44ce176caed99d545b1faa2a53 else 0))) else (if j < 465 then (if j < 464 then (if j = 463 then 0x80001865d3611cc713009856a591e0a6655 else 0) else (if j = 464 then 0x800018d5b4546297a6b49855b5e2039ea4e else 0)) else (if j < 487 then (if j = 465 then 0x80001899b1581f774b019955559deca1e6a else 0) else (if j = 487 then 0x803ff7c9d2f89fe7648ea357539e716bafd else 0)))) else (if j < 491 then (if j < 489 then (if j = 488 then 0x803ff83227df6306a084a31504228660b18 else 0) else (if j < 490 then (if j = 489 then 0x803ff8c1bfe060384488a25713ea6167b12 else 0) else (if j = 490 then 0x803ff7b1abea64b8586ba91563ea7464b0a else 0))) else (if j < 493 then (if j < 492 then (if j = 491 then 0x803ff76605d4663784959d1643fa606db17 else 0) else (if j = 492 then 0x803ff85219c3e326a4f19e15f4427366b0d else 0)) else (if j < 494 then (if j = 493 then 0x803ff851d4caa467c8bfa89484527f5eb0c else 0) else (if j = 494 then 0x803ff721b6d9a3d75d0f9fd763c66373aec else 0))))) else (if j < 502 then (if j < 498 then (if j < 496 then (if j = 495 then 0x803ff655e5e226c6e8e0a315b3de7a6def5 else 0) else (if j < 497 then (if j = 496 then 0x803ff73db8e962c6d0fea915d3d68a686e3 else 0) else (if j = 497 then 0x803ff7362ec2685650eba293b46a8b62b0c else 0))) else (if j < 500 then (if j < 499 then (if j = 498 then 0x803ff7a574cc66c914caa496340e556c704 else 0) else (if j = 499 then 0x803ff7694bdfa3f8b8fba996a3de6a6bee4 else 0)) else (if j < 501 then (if j = 500 then 0x803ff601cfc96a1761189e95f3fe5f75af4 else 0) else (if j = 501 then 0x803ff689adcca9e820e0a8d4243679672fc else 0)))) else (if j < 551 then (if j < 508 then (if j = 502 then 0x803ff719aec3e6f7254ca5d5543a7c6aae0 else 0) else (if j < 509 then (if j = 508 then 0x8000191db4579ea7eac39995f5b1f4a4249 else 0) else (if j = 509 then 0x80001955844c621842c69ad4a5c2029ee5d else 0))) else (if j < 645 then (if j < 637 then (if j = 551 then 0x800017b1e1a3a3488d4d57a659be24ba0c0 else 0) else (if j = 637 then 0x800018ae6f9859854220732698fd6389a01 else 0)) else (if j < 707 then (if j = 645 then 0x8000193297811d44f60b7b2738ad5b7fa1d else 0) else (if j = 707 then 0x800017ce749a1aa4d25471a6d8fd5f8a605 else 0)))))))

private theorem pass000 :
    segment (fun k => checkPair 152 oHint uHint (152+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 152 oHint uHint (152+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 152 oHint uHint (152+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 152 oHint uHint (152+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 152 oHint uHint (152+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 152 oHint uHint (152+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 152 oHint uHint (152+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 152 oHint uHint (152+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 152 oHint uHint (152+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 152 oHint uHint (152+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 152 oHint uHint (152+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 152 oHint uHint (152+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 152 oHint uHint (152+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 152 oHint uHint (152+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 152 oHint uHint (152+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 152 oHint uHint (152+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 152 oHint uHint (152+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 152 oHint uHint (152+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 152 oHint uHint (152+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 152 oHint uHint (152+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 152 oHint uHint (152+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 152 oHint uHint (152+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 152 oHint uHint (152+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 152 oHint uHint (152+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 152 oHint uHint (152+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 152 oHint uHint (152+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 152 oHint uHint (152+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 152 oHint uHint (152+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 152 oHint uHint (152+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 152 oHint uHint (152+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 152 oHint uHint (152+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 152 oHint uHint (152+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 152 oHint uHint (152+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 152 oHint uHint (152+k)) 528 16 := by
  decide +kernel


private theorem pass544 :
    segment (fun k => checkPair 152 oHint uHint (152+k)) 544 16 := by
  decide +kernel


private theorem pass560 :
    segment (fun k => checkPair 152 oHint uHint (152+k)) 560 16 := by
  decide +kernel


private theorem pass576 :
    segment (fun k => checkPair 152 oHint uHint (152+k)) 576 16 := by
  decide +kernel


private theorem pass592 :
    segment (fun k => checkPair 152 oHint uHint (152+k)) 592 16 := by
  decide +kernel


private theorem pass608 :
    segment (fun k => checkPair 152 oHint uHint (152+k)) 608 16 := by
  decide +kernel


private theorem pass624 :
    segment (fun k => checkPair 152 oHint uHint (152+k)) 624 7 := by
  decide +kernel


theorem checked : Rows 152 153 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 (append_segment pass048 pass064))) (append_segment (append_segment pass080 pass096) (append_segment pass112 (append_segment pass128 pass144)))) (append_segment (append_segment (append_segment pass160 pass176) (append_segment pass192 (append_segment pass208 pass224))) (append_segment (append_segment pass240 pass256) (append_segment pass272 (append_segment pass288 pass304))))) (append_segment (append_segment (append_segment (append_segment pass320 pass336) (append_segment pass352 (append_segment pass368 pass384))) (append_segment (append_segment pass400 pass416) (append_segment pass432 (append_segment pass448 pass464)))) (append_segment (append_segment (append_segment pass480 pass496) (append_segment pass512 (append_segment pass528 pass544))) (append_segment (append_segment pass560 pass576) (append_segment pass592 (append_segment pass608 pass624))))))

end Row152

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
