import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row259

private def oHint (j : Nat) : Nat := (if j < 700 then (if j < 693 then (if j < 607 then (if j < 604 then (if j = 603 then 0x492c5ffcd1888c84b71696d7c850f06af7f else 0) else (if j = 604 then 0x4ded1ffd078d490473159a15c8bd106b756 else 0)) else (if j < 692 then (if j = 607 then 0x452cbffcf18d8d73e7069616d8acda71377 else 0) else (if j = 692 then 0x860ceffcdf51ddaa9560ca978445edca135 else 0))) else (if j < 698 then (if j < 695 then (if j = 693 then 0x850d3ffca35a1e0ad565d117a46de0c1540 else 0) else (if j = 695 then 0x894ceffcc5555ddab95dd8d7a3addcc1153 else 0)) else (if j < 699 then (if j = 698 then 0x8d0e1ffc8859de7ae178d61804a5f4b6d2e else 0) else (if j = 699 then 0x8d4f6ffca6539eda7985c71ac4b5f7b7d33 else 0)))) else (if j < 705 then (if j < 703 then (if j < 701 then (if j = 700 then 0x8f0f0ffc9456df5a897dd6d8f41decb5549 else 0) else (if j = 701 then 0x8fd05ffc785e1f3a5d89cddb7475f3ac54d else 0)) else (if j < 704 then (if j = 703 then 0x8e8efffccc495f0a8d80ce99e41de8bc544 else 0) else (if j = 704 then 0x924e6ffcbd50dedaa56ee1d7d3a5e4b4558 else 0))) else (if j < 731 then (if j < 730 then (if j = 705 then 0x94d08ffcbb485fda5d94cf9a1475fdb2937 else 0) else (if j = 730 then 0xb3560dfa87006f8136c08ca0b6f27f1e300 else 0)) else (if j < 745 then (if j = 731 then 0xb398be4609006f92c6c685e117828e212d5 else 0) else (if j < 746 then (if j = 745 then 0x96904ffcde3f1ffa8d87d8d90429ecb0d4c else 0) else (if j = 746 then 0x9b0e9ffd1131202b455bf0961385d7b1157 else 0))))))

private def uHint (j : Nat) : Nat := (if j < 444 then (if j < 285 then (if j < 274 then (if j < 268 then (if j < 267 then (if j = 266 then 0x80001efa20442034d1dcf6e18389de29ea0 else 0) else (if j = 267 then 0x80001eea0044a18481fbf7a14355e7296a9 else 0)) else (if j < 269 then (if j = 268 then 0x80001f1e1548218431e1f96242fde42b2a4 else 0) else (if j < 271 then (if j = 269 then 0x80001eee183961c4f9eff5e2832de928ea5 else 0) else (if j = 271 then 0x80001dd1f24023851e1ae6a2438200302a0 else 0)))) else (if j < 282 then (if j < 278 then (if j = 274 then 0x800019ad87776bc2aec96edb6ac2444fa63 else 0) else (if j < 279 then (if j = 278 then 0x800019a97570afc2c2b26d5c3aaa524ba64 else 0) else (if j = 279 then 0x800019a17f7f3362ae3f6b1aeafe4c50261 else 0))) else (if j < 283 then (if j = 282 then 0x800019c56d783211f6a56b9afade594b26d else 0) else (if j < 284 then (if j = 283 then 0x800019a19a73b052fe6d6c1cda765850255 else 0) else (if j = 284 then 0x80001989718477d2f5e9675a8b2a594fe5f else 0))))) else (if j < 290 then (if j < 287 then (if j < 286 then (if j = 285 then 0x800019996487f7626a0d65d9eb2a6550661 else 0) else (if j = 286 then 0x80001e3a1e4e21d475e1ede2f335ec32695 else 0)) else (if j < 288 then (if j = 287 then 0x80001dfe0442a344da08eb232325f83029d else 0) else (if j < 289 then (if j = 288 then 0x80001dc22146219535f0e52333a1f133e8f else 0) else (if j = 289 then 0x80001e363244a154f1dfefa3931de92fa97 else 0)))) else (if j < 385 then (if j < 291 then (if j = 290 then 0x80008f9e103de3149dbbffe1e2d5e6282a5 else 0) else (if j < 384 then (if j = 291 then 0x800019e15e7bf3d34e2f70599b0a524d661 else 0) else (if j = 384 then 0x803ff61e396613f6cbbe29a888ddad5df7c else 0))) else (if j < 386 then (if j = 385 then 0x803ff6f26167ce3673cd202b7889c95ff63 else 0) else (if j < 388 then (if j = 386 then 0x803ff58e5e698f97efae2da868c9c05c767 else 0) else (if j = 388 then 0x803ff5a9fe6c8fa97f9733a52961b057f7e else 0)))))) else (if j < 562 then (if j < 465 then (if j < 455 then (if j < 448 then (if j = 444 then 0x800014ba75c79467622b7594be615a60e6a else 0) else (if j = 448 then 0x8000143656d412281a3071157e795162a6c else 0)) else (if j < 456 then (if j = 455 then 0x800016b21892d064dfb257206af1ae81a2c else 0) else (if j < 457 then (if j = 456 then 0x8000151a5cc69247c23973963dcd646266e else 0) else (if j = 457 then 0x8000146e7acb53c722437694fe4d555ee74 else 0)))) else (if j < 469 then (if j < 466 then (if j = 465 then 0x803884ba2162d83697ff8f90e8297b607ae else 0) else (if j < 467 then (if j = 466 then 0x803ff60e7f70d0559bd729abd7edc76135b else 0) else (if j = 467 then 0x803ff642246fce17efb93527488dbf5af6f else 0))) else (if j < 470 then (if j = 469 then 0x803ff67a6477c90763c12a2b6825d95cf53 else 0) else (if j < 505 then (if j = 470 then 0x803ff5ea786f4b3787c533e92825d45d352 else 0) else (if j = 505 then 0x8000145255bd5727ae4d76574d455965673 else 0))))) else (if j < 643 then (if j < 570 then (if j < 563 then (if j = 562 then 0x80001c6d3a7aa1961221d586ba82503f652 else 0) else (if j < 567 then (if j = 563 then 0x80001b250a80e4d6ce27c20a9a625941a54 else 0) else (if j = 567 then 0x80001cd555825f55d9fedb85eaae473fa44 else 0))) else (if j < 572 then (if j = 570 then 0x80001ad51c8025a67e34bd4aca466545a50 else 0) else (if j < 573 then (if j = 572 then 0x80001b4d2e7ee3a65e30c40a0a565344a54 else 0) else (if j = 573 then 0x80001c214a8421e611f8d0086a8e554123d else 0)))) else (if j < 766 then (if j < 644 then (if j = 643 then 0x8038ea6a4e51e9c66d99fcc01c2db436a6e else 0) else (if j < 708 then (if j = 644 then 0x80388aea5853e645a1d5ffc01be9b839e64 else 0) else (if j = 708 then 0x80370ab24d61a565d9b5ffc23b35c63ae5d else 0))) else (if j < 778 then (if j = 766 then 0x803ff5dd8eac3de660d52e15ec8b7a629c8 else 0) else (if j < 779 then (if j = 778 then 0x803ff69158afbf13f95422d72cab746b9b8 else 0) else (if j = 779 then 0x803ff559c7b27e17506532d44cc75f629dc else 0)))))))

private theorem pass000 :
    segment (fun k => checkPair 259 oHint uHint (259+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 259 oHint uHint (259+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 259 oHint uHint (259+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 259 oHint uHint (259+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 259 oHint uHint (259+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 259 oHint uHint (259+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 259 oHint uHint (259+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 259 oHint uHint (259+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 259 oHint uHint (259+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 259 oHint uHint (259+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 259 oHint uHint (259+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 259 oHint uHint (259+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 259 oHint uHint (259+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 259 oHint uHint (259+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 259 oHint uHint (259+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 259 oHint uHint (259+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 259 oHint uHint (259+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 259 oHint uHint (259+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 259 oHint uHint (259+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 259 oHint uHint (259+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 259 oHint uHint (259+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 259 oHint uHint (259+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 259 oHint uHint (259+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 259 oHint uHint (259+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 259 oHint uHint (259+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 259 oHint uHint (259+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 259 oHint uHint (259+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 259 oHint uHint (259+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 259 oHint uHint (259+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 259 oHint uHint (259+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 259 oHint uHint (259+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 259 oHint uHint (259+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 259 oHint uHint (259+k)) 512 12 := by
  decide +kernel


theorem checked : Rows 259 260 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 pass048)) (append_segment (append_segment pass064 pass080) (append_segment pass096 pass112))) (append_segment (append_segment (append_segment pass128 pass144) (append_segment pass160 pass176)) (append_segment (append_segment pass192 pass208) (append_segment pass224 pass240)))) (append_segment (append_segment (append_segment (append_segment pass256 pass272) (append_segment pass288 pass304)) (append_segment (append_segment pass320 pass336) (append_segment pass352 pass368))) (append_segment (append_segment (append_segment pass384 pass400) (append_segment pass416 pass432)) (append_segment (append_segment pass448 pass464) (append_segment pass480 (append_segment pass496 pass512))))))

end Row259

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
