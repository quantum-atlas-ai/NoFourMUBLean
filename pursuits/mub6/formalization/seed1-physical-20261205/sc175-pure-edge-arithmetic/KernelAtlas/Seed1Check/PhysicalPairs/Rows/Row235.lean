import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row235

private def oHint (j : Nat) : Nat := (if j < 432 then (if j < 427 then (if j < 425 then (if j < 424 then (if j = 423 then 0x56ef7b24c55f25bde535a65efa96b488001 else 0) else (if j = 424 then 0x51ee7b7cc15763ce0954aadd8a2aa693401 else 0)) else (if j < 426 then (if j = 425 then 0x4b2e2c04b453e42e413fb39cba0e8498801 else 0) else (if j = 426 then 0x5c6f3ae0756ea5bd75739a212b4eba7f001 else 0))) else (if j < 429 then (if j < 428 then (if j = 427 then 0x5c6eab1c317d254d41819de2db26ad7a001 else 0) else (if j = 428 then 0x62ef4a78467f650d398e9662eb96cb72c01 else 0)) else (if j < 430 then (if j = 429 then 0x522deba48a5c645dcd75a51e7a9a9a91801 else 0) else (if j < 431 then (if j = 430 then 0x522d5be0436ba3fdad7ea9205a728c8bc01 else 0) else (if j = 431 then 0x5dee2b0c168163ed25a89a62eb22b47b801 else 0))))) else (if j < 436 then (if j < 434 then (if j < 433 then (if j = 432 then 0x5bae8b201d78e65d2d9c96a28bbaa47b801 else 0) else (if j = 433 then 0x5dee2ad82378251d3db496222bcab379001 else 0)) else (if j < 435 then (if j = 434 then 0x5fad0ad40185656cadc195e36b9e9b74c21 else 0) else (if j = 435 then 0x5eec0b0c0182e50c81d09562fb468b7b036 else 0))) else (if j < 438 then (if j < 437 then (if j = 436 then 0x6a6e59ec019aa46c39d08be4fbfec068025 else 0) else (if j = 437 then 0x6a2f99d40195261c71c887a4ec8ec767411 else 0)) else (if j < 439 then (if j = 438 then 0x6cac59bc01a0252b4df487652bda9968863 else 0) else (if j < 440 then (if j = 439 then 0x696cf9ec0198a44bf9e98b648bdeaa6b840 else 0) else (if j = 440 then 0x73b076d401c4279a9a2479e69d92d556821 else 0))))))

private def uHint (j : Nat) : Nat := (if j < 447 then (if j < 319 then (if j < 298 then (if j < 271 then (if j < 267 then (if j = 266 then 0x80001a2a7c86ea13b54da6a9e8c29e49cd3 else 0) else (if j < 269 then (if j = 267 then 0x80001a564f89ea934975a7a918e2994b4d2 else 0) else (if j = 269 then 0x8000199e478b26950179a567f8be85500f8 else 0))) else (if j < 290 then (if j = 271 then 0x8000192a258ea904b597a5e728ea89500f3 else 0) else (if j < 293 then (if j = 290 then 0x800019de21a065e5293caaa7f87a894f0f5 else 0) else (if j = 293 then 0x800017f20787cb99babfaa21c979565ea15 else 0)))) else (if j < 314 then (if j < 299 then (if j = 298 then 0x800017a201944fc92a86a46179cd6b5aa15 else 0) else (if j < 305 then (if j = 299 then 0x800017e63b87445a1eeca9e1c9a5455ca23 else 0) else (if j = 305 then 0x8000168e2189455a9726a7223971435ee2f else 0))) else (if j < 316 then (if j = 314 then 0x80397e21ce609cf649caffd2b8d5567f54e else 0) else (if j < 317 then (if j = 316 then 0x803a7ec58f5aa0b3f64bffd32939517b542 else 0) else (if j = 317 then 0x803a1e3d87695a14ba77ffd348f9517ed43 else 0))))) else (if j < 333 then (if j < 322 then (if j < 320 then (if j = 319 then 0x803a3d7de763d0281629ffd228c15e83945 else 0) else (if j < 321 then (if j = 320 then 0x803abeb1a85bd9933ad6ffd20959567f537 else 0) else (if j = 321 then 0x803bff117f569e8282d9ffd28999507b933 else 0))) else (if j < 326 then (if j = 322 then 0x803b8e6d736757532f16ffd2b959517f132 else 0) else (if j < 329 then (if j = 326 then 0x803d8ed59b6015d1eb5cffd269955a7dd23 else 0) else (if j = 329 then 0x803adbf1f576447d759bffd288315e88553 else 0)))) else (if j < 443 then (if j < 378 then (if j = 333 then 0x80001761f393060adedba76169a16259e24 else 0) else (if j < 418 then (if j = 378 then 0x803ff5acf17e222c1280636d5809e8aa90b else 0) else (if j = 418 then 0x803c7d79b76408b7b6e9ffd1889d5e88543 else 0))) else (if j < 445 then (if j < 444 then (if j = 443 then 0x800019395286e7f63a316b55693e757ae4b else 0) else (if j = 444 then 0x80001951599a2416a1fe669599866d7c64d else 0)) else (if j < 446 then (if j = 445 then 0x800019d56290e375b23b6a148972657a266 else 0) else (if j = 446 then 0x800018dd1492e5d75a3464d6895e6a7d64e else 0)))))) else (if j < 695 then (if j < 531 then (if j < 504 then (if j < 457 then (if j = 447 then 0x800018e98388e497120f6ad66942697e23d else 0) else (if j < 503 then (if j = 457 then 0x800018797596e3362e4d6955698e657ae51 else 0) else (if j = 503 then 0x800018d9097b6a970a6369d66916717ba4b else 0))) else (if j < 505 then (if j = 504 then 0x800018754b7f6657be436917591e667f23c else 0) else (if j < 506 then (if j = 505 then 0x800017a1388b27f7465f6896f94a6f7ca3b else 0) else (if j = 506 then 0x8000186d73836775be766e15593a6d79a4f else 0)))) else (if j < 544 then (if j < 532 then (if j = 531 then 0x8000168e276fe4186a1c6a9bd9ddde83a37 else 0) else (if j < 541 then (if j = 532 then 0x80001759d37325b7be406f9c19fdd581629 else 0) else (if j = 541 then 0x80001705be5e64885aac61e09831ef86a5a else 0))) else (if j < 658 then (if j < 551 then (if j = 544 then 0x80001789837c26c84e2c735b39c9d787a1b else 0) else (if j = 551 then 0x80001939b1725e87ba62711dba49bb7ee18 else 0)) else (if j < 692 then (if j = 658 then 0x800016095b8ea03ce9a9a3a0d8be81748e6 else 0) else (if j = 692 then 0x800019c5309a9339ea468750db017d97e39 else 0))))) else (if j < 742 then (if j < 702 then (if j < 699 then (if j = 695 then 0x80001c189ea09648e23f84917b996e93636 else 0) else (if j < 700 then (if j = 699 then 0x80001c008a9bd708ee5c8391eb2d7693e46 else 0) else (if j = 700 then 0x8000fe5c01a3d6f83e5c84915bf96391a34 else 0))) else (if j < 706 then (if j = 702 then 0x80001c8092a1d4b8526782912b757892249 else 0) else (if j < 741 then (if j = 706 then 0x800bef2c01991a66ee6d80561b0d9188e28 else 0) else (if j = 741 then 0x8000192d3965e784ff2fa06d66ba575b539 else 0)))) else (if j < 747 then (if j < 743 then (if j = 742 then 0x800019a90645a6f587a8a3ae86c6555b11b else 0) else (if j < 746 then (if j = 743 then 0x800019cd6c656415a6e1a32cb6c24360d36 else 0) else (if j = 746 then 0x800a4ffc0a8519d7267c7c552b518d8ae34 else 0))) else (if j < 758 then (if j < 751 then (if j = 747 then 0x800ddfec01889a9706767d56aad59d8962c else 0) else (if j = 751 then 0x80100ffd14441f86de2e7b9a3aa1b083a0e else 0)) else (if j < 760 then (if j = 758 then 0x800019b54f59a3c53b54a0ae26a64b5f130 else 0) else (if j = 760 then 0x800018bd955665e75eb0a12c1702486292c else 0)))))))

private theorem pass000 :
    segment (fun k => checkPair 235 oHint uHint (235+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 235 oHint uHint (235+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 235 oHint uHint (235+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 235 oHint uHint (235+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 235 oHint uHint (235+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 235 oHint uHint (235+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 235 oHint uHint (235+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 235 oHint uHint (235+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 235 oHint uHint (235+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 235 oHint uHint (235+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 235 oHint uHint (235+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 235 oHint uHint (235+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 235 oHint uHint (235+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 235 oHint uHint (235+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 235 oHint uHint (235+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 235 oHint uHint (235+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 235 oHint uHint (235+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 235 oHint uHint (235+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 235 oHint uHint (235+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 235 oHint uHint (235+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 235 oHint uHint (235+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 235 oHint uHint (235+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 235 oHint uHint (235+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 235 oHint uHint (235+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 235 oHint uHint (235+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 235 oHint uHint (235+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 235 oHint uHint (235+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 235 oHint uHint (235+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 235 oHint uHint (235+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 235 oHint uHint (235+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 235 oHint uHint (235+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 235 oHint uHint (235+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 235 oHint uHint (235+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 235 oHint uHint (235+k)) 528 16 := by
  decide +kernel


private theorem pass544 :
    segment (fun k => checkPair 235 oHint uHint (235+k)) 544 4 := by
  decide +kernel


theorem checked : Rows 235 236 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 pass048)) (append_segment (append_segment pass064 pass080) (append_segment pass096 pass112))) (append_segment (append_segment (append_segment pass128 pass144) (append_segment pass160 pass176)) (append_segment (append_segment pass192 pass208) (append_segment pass224 (append_segment pass240 pass256))))) (append_segment (append_segment (append_segment (append_segment pass272 pass288) (append_segment pass304 pass320)) (append_segment (append_segment pass336 pass352) (append_segment pass368 (append_segment pass384 pass400)))) (append_segment (append_segment (append_segment pass416 pass432) (append_segment pass448 pass464)) (append_segment (append_segment pass480 pass496) (append_segment pass512 (append_segment pass528 pass544))))))

end Row235

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
