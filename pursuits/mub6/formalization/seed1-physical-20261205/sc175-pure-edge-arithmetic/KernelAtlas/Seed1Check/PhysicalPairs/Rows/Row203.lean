import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row203

private def oHint (j : Nat) : Nat := (if j < 503 then (if j < 447 then (if j < 445 then (if j < 444 then (if j = 443 then 0x5852ca6a4b9ac25b91bc83e79005c79ff2a else 0) else (if j = 444 then 0x5ad31ae256a2c02b699c88274005cda1314 else 0)) else (if j < 446 then (if j = 445 then 0x5d53cace539d001b01d685e6d06dd89df0b else 0) else (if j = 446 then 0x5d521bbe0c9a802bfdad86663005c7a671b else 0))) else (if j < 456 then (if j < 448 then (if j = 447 then 0x5d521ae24aa2409b71a484e71005d1a3715 else 0) else (if j = 448 then 0x6311bbd227a1801b898c89a57019d0a8b03 else 0)) else (if j < 457 then (if j = 456 then 0x65935b7a339f001b01c186e560d5e0a26eb else 0) else (if j = 457 then 0x64922b524ca1801af1ae8b255029dca5afd else 0)))) else (if j < 618 then (if j < 505 then (if j < 504 then (if j = 503 then 0x5d114b81e69182ec75c283e5d005c0a872a else 0) else (if j = 504 then 0x6090fbc9fa9880bc21b683a5c005caa9f1b else 0)) else (if j < 506 then (if j = 505 then 0x63d0dba60499c2dbe59c88a4d005caabf10 else 0) else (if j = 506 then 0x63d15b16369b421b41bc89651005d9a6f0e else 0))) else (if j < 725 then (if j < 721 then (if j = 618 then 0xdd1ea3fead2f3f0df03300705057f5e1d62 else 0) else (if j = 721 then 0x8eb54a21618639b5f0daffe29492ec450b9 else 0)) else (if j < 726 then (if j = 725 then 0x89b8b825f37e3e264487ffe794b2f739883 else 0) else (if j < 739 then (if j = 726 then 0x8778179e12753e66ac8effe8750aed34c7d else 0) else (if j = 739 then 0x80f7a7ce4f73bc377c3effe743fb06348bc else 0))))))

private def uHint (j : Nat) : Nat := (if j < 379 then (if j < 283 then (if j < 224 then (if j < 215 then (if j < 211 then (if j < 209 then (if j = 207 then 0x80001655b16c9abae6b34b5be8b95eb62ac else 0) else (if j = 209 then 0x80001649bc7ed71af2974d5bb8ad68b46a5 else 0)) else (if j < 214 then (if j = 211 then 0x800017456e739bcace924c1bd8b16cb6a9c else 0) else (if j = 214 then 0x80001835956a5a5a62834e5c28b569b5296 else 0))) else (if j < 219 then (if j < 218 then (if j = 215 then 0x800015d9fa8527c8fdc04c5a59123c96252 else 0) else (if j = 218 then 0x8000159db581a8e8da1a46d9a9563d96660 else 0)) else (if j < 220 then (if j = 219 then 0x800015ca0490a59809eb5359a8f23f92654 else 0) else (if j = 220 then 0x800016863b8167a8259a50db78e23e9064d else 0)))) else (if j < 261 then (if j < 228 then (if j < 226 then (if j = 224 then 0x80001621f779657929fa4bdad9022697e5f else 0) else (if j = 226 then 0x80001636497527e8c1a6529bb8d62d92e4d else 0)) else (if j < 260 then (if j = 228 then 0x8000159607762ae861f546da896a379425c else 0) else (if j = 260 then 0x80060ffdcb265ff3bea9b7615566195c628 else 0))) else (if j < 281 then (if j < 263 then (if j = 261 then 0x80001e4e741b5ef45284be22955e0157e27 else 0) else (if j = 263 then 0x80031ffe16102033f6a4c4e1c51a1555e1d else 0)) else (if j < 282 then (if j = 281 then 0x803ff5413aa74e3ee23fc49616fe9c44a20 else 0) else (if j = 282 then 0x803ff5918d93531c2287969639365658240 else 0))))) else (if j < 323 then (if j < 316 then (if j < 291 then (if j < 284 then (if j = 283 then 0x803ff60df07f4a5e0a66981568d66553e61 else 0) else (if j = 284 then 0x803ff5515b92d87cd24b9d9608ea3254e6b else 0)) else (if j < 311 then (if j = 291 then 0x803ff6cd858c119d821e98d728be575165f else 0) else (if j = 311 then 0x8038763e048cc47ffdf5b217a6ee8a4fe38 else 0))) else (if j < 321 then (if j < 320 then (if j = 316 then 0x800017ee7c83da4c08d54aa85a6554a85c1 else 0) else (if j = 320 then 0x8000170a9783571bcd384768ea6966a89b0 else 0)) else (if j < 322 then (if j = 321 then 0x8000180e4c871be98d744e673a716da59b4 else 0) else (if j = 322 then 0x800017024f95597a5d6f4867aaa57ca69a6 else 0)))) else (if j < 331 then (if j < 326 then (if j < 325 then (if j = 323 then 0x800017fa838cd52c60e344a86aa158ac5b5 else 0) else (if j = 325 then 0x800017a69f88517b556d4228eaad63ad1a7 else 0)) else (if j < 327 then (if j = 326 then 0x800018024d92587899bd49671ac97aa71a3 else 0) else (if j = 327 then 0x800016ae3ca0164a7d9845273ad589a8599 else 0))) else (if j < 372 then (if j < 356 then (if j = 331 then 0x800018365993d3ca3d8144277add6aac9a5 else 0) else (if j = 356 then 0x803fb827765a66a17a4c1dfff60d9073aa7 else 0)) else (if j < 374 then (if j = 372 then 0x803a18cf0660655006f02ef8e64da678e9a else 0) else (if j = 374 then 0x803f782b5b5f1e50073a1f3e360d9a766ab else 0)))))) else (if j < 428 then (if j < 394 then (if j < 383 then (if j < 381 then (if j < 380 then (if j = 379 then 0x80347925fedd90c57dda2de31ffd248adcb else 0) else (if j = 380 then 0x8034492a37d45295c9972f62fffd1c8add2 else 0)) else (if j < 382 then (if j = 381 then 0x8034e9aa35da1374e18d2aa37ffd1a8d5d6 else 0) else (if j = 382 then 0x803569923bd61146396b2de31ffd1789dde else 0))) else (if j < 391 then (if j < 389 then (if j = 383 then 0x803519726bced515b5442e231ffd0f8b9e0 else 0) else (if j = 389 then 0x80340845ecdcd015f6173262cffd2b87dc2 else 0)) else (if j < 392 then (if j = 391 then 0x8034c8d21fd812a551d22e630ffd208b1cd else 0) else (if j = 392 then 0x803447adefdad2e5d21e32233ffd25871c4 else 0)))) else (if j < 417 then (if j < 396 then (if j < 395 then (if j = 394 then 0x803438c9fdd9129619c230a35ffd1c881d0 else 0) else (if j = 395 then 0x803508b5e0df924536072e638ffd22899c9 else 0)) else (if j < 416 then (if j = 396 then 0x8034e8ae26d490869db43262bffd1d875d5 else 0) else (if j = 416 then 0x800017066093958975dd47e76aad88a8599 else 0))) else (if j < 419 then (if j < 418 then (if j = 417 then 0x8000166e969acdeb95a33e28cad17facd94 else 0) else (if j = 418 then 0x80001676b188cebd8d4651a899c980a9996 else 0)) else (if j < 425 then (if j = 419 then 0x8000162e5f9dd15ca16446679a7589ab598 else 0) else (if j = 425 then 0x8000159a188029c909aa4c56c9f2629263c else 0))))) else (if j < 675 then (if j < 536 then (if j < 441 then (if j < 429 then (if j = 428 then 0x80001545e794e727be1655d5f9f2558a64e else 0) else (if j = 429 then 0x800014b5e183ea894dee511599f66090244 else 0)) else (if j < 452 then (if j = 441 then 0x803fe8af235e9010efff0f7fa5f19f752dc else 0) else (if j = 452 then 0x8039097ae05adcd0078a29372675b37aeb1 else 0))) else (if j < 673 then (if j < 672 then (if j = 536 then 0x803ff7723a8dab35e186352207ff137f9f8 else 0) else (if j = 672 then 0x800014ca6eac9747fe451ee69d651f91a5f else 0)) else (if j < 674 then (if j = 673 then 0x8000151249c057870a4118674e1d059125a else 0) else (if j = 674 then 0x800014f249ce15969a5113e7dea4f58ea5c else 0)))) else (if j < 719 then (if j < 677 then (if j < 676 then (if j = 675 then 0x800014d61dc718e7862e1ce6ddfd0991254 else 0) else (if j = 676 then 0x800014f63bc115078e5d16a6be350691264 else 0)) else (if j < 679 then (if j = 677 then 0x800015ae17d1d3965e730f67aec8f090665 else 0) else (if j = 679 then 0x800015a5e5c957774a5118a69e250492a5d else 0))) else (if j < 767 then (if j < 766 then (if j = 719 then 0x80001b9470f7933342e219a76fd4c089245 else 0) else (if j = 766 then 0x80360591e95660affd55331a497db3e11f8 else 0)) else (if j < 779 then (if j = 767 then 0x8036c5c9b75a232ffd4137598955abe69ef else 0) else (if j < 781 then (if j = 779 then 0x8035d5b9e25b1fcffd4b38d9b935b3e1dfa else 0) else (if j = 781 then 0x8037a611ad5fe2dffd272cda29a1abeb1eb else 0))))))))

private theorem pass000 :
    segment (fun k => checkPair 203 oHint uHint (203+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 203 oHint uHint (203+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 203 oHint uHint (203+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 203 oHint uHint (203+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 203 oHint uHint (203+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 203 oHint uHint (203+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 203 oHint uHint (203+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 203 oHint uHint (203+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 203 oHint uHint (203+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 203 oHint uHint (203+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 203 oHint uHint (203+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 203 oHint uHint (203+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 203 oHint uHint (203+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 203 oHint uHint (203+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 203 oHint uHint (203+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 203 oHint uHint (203+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 203 oHint uHint (203+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 203 oHint uHint (203+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 203 oHint uHint (203+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 203 oHint uHint (203+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 203 oHint uHint (203+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 203 oHint uHint (203+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 203 oHint uHint (203+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 203 oHint uHint (203+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 203 oHint uHint (203+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 203 oHint uHint (203+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 203 oHint uHint (203+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 203 oHint uHint (203+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 203 oHint uHint (203+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 203 oHint uHint (203+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 203 oHint uHint (203+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 203 oHint uHint (203+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 203 oHint uHint (203+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 203 oHint uHint (203+k)) 528 16 := by
  decide +kernel


private theorem pass544 :
    segment (fun k => checkPair 203 oHint uHint (203+k)) 544 16 := by
  decide +kernel


private theorem pass560 :
    segment (fun k => checkPair 203 oHint uHint (203+k)) 560 16 := by
  decide +kernel


private theorem pass576 :
    segment (fun k => checkPair 203 oHint uHint (203+k)) 576 4 := by
  decide +kernel


theorem checked : Rows 203 204 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 pass048)) (append_segment (append_segment pass064 pass080) (append_segment pass096 (append_segment pass112 pass128)))) (append_segment (append_segment (append_segment pass144 pass160) (append_segment pass176 pass192)) (append_segment (append_segment pass208 pass224) (append_segment pass240 (append_segment pass256 pass272))))) (append_segment (append_segment (append_segment (append_segment pass288 pass304) (append_segment pass320 pass336)) (append_segment (append_segment pass352 pass368) (append_segment pass384 (append_segment pass400 pass416)))) (append_segment (append_segment (append_segment pass432 pass448) (append_segment pass464 (append_segment pass480 pass496))) (append_segment (append_segment pass512 pass528) (append_segment pass544 (append_segment pass560 pass576))))))

end Row203

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
