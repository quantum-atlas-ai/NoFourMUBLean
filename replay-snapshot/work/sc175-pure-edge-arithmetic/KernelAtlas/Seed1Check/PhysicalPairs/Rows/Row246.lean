import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row246

private def oHint (j : Nat) : Nat := (if j < 692 then (if j < 600 then (if j < 527 then (if j < 524 then (if j < 523 then (if j = 522 then 0x4a742ffd0198c7740b1f78a985c4c66bba5 else 0) else (if j = 523 then 0x49f24ffcfb9089f3e7297ee635e8c76cbb3 else 0)) else (if j < 525 then (if j = 524 then 0x4330affcde968c037b246a6ca534c978b9a else 0) else (if j < 526 then (if j = 525 then 0x49f39ffd469842d42b227524f6b4df6a7ad else 0) else (if j = 526 then 0x4a31bffd2d9889e33b007a64f6b4d67477a else 0)))) else (if j < 529 then (if j < 528 then (if j = 527 then 0x4a31affcdc96497473137ca5b6ecc869f8f else 0) else (if j = 528 then 0x4af21ffd1f9408f3df0a8421d718ca6c797 else 0)) else (if j < 530 then (if j = 529 then 0x472feffcd995cea383017b67166cbb75b7c else 0) else (if j < 599 then (if j = 530 then 0x44aebffce7924cb4030376a5b6bcc47378f else 0) else (if j = 599 then 0x4af35ffd3b9a04942f067ca247c0d569786 else 0))))) else (if j < 605 then (if j < 602 then (if j < 601 then (if j = 600 then 0x45efdffd1099c8d3cf046ae7b6d0df76375 else 0) else (if j = 601 then 0x47b0dffd0f978b23baf180e27790bd71377 else 0)) else (if j < 603 then (if j = 602 then 0x47312ffd51974543eb0375e19794e371789 else 0) else (if j < 604 then (if j = 603 then 0x43efbffd1993891446f679e227b0c46fb8f else 0) else (if j = 604 then 0x45f15ffd589a8523eaef75e18820de73365 else 0)))) else (if j < 607 then (if j < 606 then (if j = 605 then 0x432ddffd07954e5346e975e4b724c17af6f else 0) else (if j = 606 then 0x43ae7ffd1099cb63aae56ee577a0cf79759 else 0)) else (if j < 689 then (if j = 607 then 0x3eafaffd3198cad372e177e0f82cae77f7f else 0) else (if j < 690 then (if j = 689 then 0x7806dffc8a6b98aca51eea8de49d87d9d68 else 0) else (if j = 690 then 0x7d893ffc91675b5bb935da53a429aad315f else 0)))))) else (if j < 702 then (if j < 697 then (if j < 694 then (if j < 693 then (if j = 692 then 0x88c9effcae5cdc2bb137e65213e5c8cf549 else 0) else (if j = 693 then 0x86c95ffc68649c2c413bf090843da8ca159 else 0)) else (if j < 695 then (if j = 694 then 0x8c889ff857699bdc6d31ffcfc3c1a4c2968 else 0) else (if j < 696 then (if j = 695 then 0x8f49bffc8b619d1bf525fb510335bac5567 else 0) else (if j = 696 then 0x8b47fffc8962daec3537f350a405b8c994b else 0)))) else (if j < 699 then (if j < 698 then (if j = 697 then 0x8a87cffca3509bcca93bf34ec499bcd0d24 else 0) else (if j = 698 then 0x8fc9affc605bdc5c8551fb8f3491b4c1942 else 0)) else (if j < 700 then (if j = 699 then 0x928bdffc72591e1bb95feb13e43dd0bd93f else 0) else (if j < 701 then (if j = 700 then 0x958bdffc6b5e1e5bd946fc90e3c5c7ba95b else 0) else (if j = 701 then 0x960c5ffc45625e8bd159f8530401c5b295e else 0))))) else (if j < 730 then (if j < 704 then (if j < 703 then (if j = 702 then 0x994a5ffca1579cdbed3dfe91037dd5be546 else 0) else (if j = 703 then 0x964c8ffc9a521f1b8150f0144371d6bdd4f else 0)) else (if j < 705 then (if j = 704 then 0x99ccff68a75cde9ba13dffd16365cfb3d70 else 0) else (if j < 706 then (if j = 705 then 0x9d4daffc9c4b1f6b8d61f752a3e1e6b653e else 0) else (if j = 706 then 0x9f8f3ffc8453206b3d5efb92d3d1e2aa160 else 0)))) else (if j < 747 then (if j < 745 then (if j = 730 then 0xc7dbae6a390837e0069eba4fc7bac41270b else 0) else (if j < 746 then (if j = 745 then 0xa10dfffcb445204b9d50ff52c351e1b314f else 0) else (if j = 746 then 0xa24f8ee9024420eba93fffd36329ddab96d else 0))) else (if j < 748 then (if j = 747 then 0xa4d0cffcdd3261eb5169f8536415efa814c else 0) else (if j < 749 then (if j = 748 then 0xa3511ed11b3ea20b5d41ffd1f3bde1a4d75 else 0) else (if j = 749 then 0xa591cdf9693221fbc942ffd2b3d1dba2175 else 0)))))))

private def uHint (j : Nat) : Nat := (if j < 309 then (if j < 280 then (if j < 274 then (if j < 271 then (if j < 270 then (if j = 268 then 0x80001f221e519f4411dee66801fdc143e92 else 0) else (if j = 270 then 0x8002effde64e2064a9b4ece083e5b447a76 else 0)) else (if j < 272 then (if j = 271 then 0x80001da5ec44a2951e28d4a80279e14768f else 0) else (if j = 272 then 0x800018a5b57ddc64bb2e4b3316625063e2a else 0))) else (if j < 277 then (if j < 275 then (if j = 274 then 0x800019a9b871697226f247f5c5b66d5f231 else 0) else (if j = 275 then 0x80001911cd7127539aca493555da6661a26 else 0)) else (if j < 278 then (if j = 277 then 0x800019b5c66de7a3e69e4d3495e26561623 else 0) else (if j < 279 then (if j = 278 then 0x80001985a1682f8242d145b655b27b5be33 else 0) else (if j = 279 then 0x80001999ae7b34f1c6413f35c5fe7861230 else 0))))) else (if j < 286 then (if j < 283 then (if j < 282 then (if j = 280 then 0x8000195dcb7b7063aa0043b476426565623 else 0) else (if j = 282 then 0x800019e59b7172d0d2c440b6c59a855be3c else 0)) else (if j < 284 then (if j = 283 then 0x800019ddd469b0c222794577355a825f625 else 0) else (if j < 285 then (if j = 284 then 0x8000198da280fba1d1ce38f5e61e886122f else 0) else (if j = 285 then 0x800019f19b843be0c5ef3935b5f69760230 else 0)))) else (if j < 288 then (if j < 287 then (if j = 286 then 0x80001dc62c5e5f2491d5dae8e229cc49a87 else 0) else (if j = 287 then 0x80001dddfa4d60b50a0fd9688235d647290 else 0)) else (if j < 289 then (if j = 288 then 0x80001d3e3650dfb559e9d3a8e291d449a80 else 0) else (if j < 291 then (if j = 289 then 0x80001dea3c54dd2549d4dce97219c646a8a else 0) else (if j = 291 then 0x80001a258c73b532722e44f4d5f2805e22f else 0)))))) else (if j < 452 then (if j < 389 then (if j < 312 then (if j < 310 then (if j = 309 then 0x80001921eb693013ee2d463665aa7362e1b else 0) else (if j = 310 then 0x80001931f3717653a1b33fb695ca7f64e18 else 0)) else (if j < 357 then (if j = 312 then 0x80001961c67ef813ad7e3e33d69e7165e20 else 0) else (if j < 359 then (if j = 357 then 0x80015596569461e92d8e27fff555dd951da else 0) else (if j = 359 then 0x800015a627882a18619a2e7d55b5de949d6 else 0)))) else (if j < 397 then (if j < 395 then (if j = 389 then 0x803b78d1275fd7effdad547b102dd7d89b3 else 0) else (if j = 395 then 0x803ae8910d719b1f797d4fbcd005d2d89ba else 0)) else (if j < 441 then (if j = 397 then 0x803e7829683ee50ffd4a513a90c9b9dbdaf else 0) else (if j < 448 then (if j = 441 then 0x80001655fc8c5e685a46333d2549cc93df2 else 0) else (if j = 448 then 0x8000145e3fc354589a385a635b0d777724a else 0))))) else (if j < 496 then (if j < 460 then (if j < 457 then (if j = 452 then 0x8000174df483a425369e32bbe589dd901f9 else 0) else (if j = 457 then 0x8000149665b9d62776525d639ae57773e52 else 0)) else (if j < 463 then (if j = 460 then 0x803773e6046798a76bff745bf699826eb8e else 0) else (if j < 465 then (if j = 463 then 0x8036b4e601649856c3ff725aa6dd9171380 else 0) else (if j = 465 then 0x803854c9ff63d886e3ff6d1d7691836df96 else 0)))) else (if j < 509 then (if j < 499 then (if j = 496 then 0x800014720eb89658926c8eea05456f6eea0 else 0) else (if j = 499 then 0x800014c5cbae1799767886aa85696e7429e else 0)) else (if j < 618 then (if j = 509 then 0x8039850de15d1787c3ff6c5f46157e697b3 else 0) else (if j < 671 then (if j = 618 then 0x803ffc01d4a455380d3f7fcf7ccd6b8de3c else 0) else (if j = 671 then 0x800017b5f386f3966934a6c87a822175246 else 0)))))))

private theorem pass000 :
    segment (fun k => checkPair 246 oHint uHint (246+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 246 oHint uHint (246+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 246 oHint uHint (246+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 246 oHint uHint (246+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 246 oHint uHint (246+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 246 oHint uHint (246+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 246 oHint uHint (246+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 246 oHint uHint (246+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 246 oHint uHint (246+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 246 oHint uHint (246+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 246 oHint uHint (246+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 246 oHint uHint (246+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 246 oHint uHint (246+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 246 oHint uHint (246+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 246 oHint uHint (246+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 246 oHint uHint (246+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 246 oHint uHint (246+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 246 oHint uHint (246+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 246 oHint uHint (246+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 246 oHint uHint (246+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 246 oHint uHint (246+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 246 oHint uHint (246+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 246 oHint uHint (246+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 246 oHint uHint (246+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 246 oHint uHint (246+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 246 oHint uHint (246+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 246 oHint uHint (246+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 246 oHint uHint (246+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 246 oHint uHint (246+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 246 oHint uHint (246+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 246 oHint uHint (246+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 246 oHint uHint (246+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 246 oHint uHint (246+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 246 oHint uHint (246+k)) 528 9 := by
  decide +kernel


theorem checked : Rows 246 247 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 pass048)) (append_segment (append_segment pass064 pass080) (append_segment pass096 pass112))) (append_segment (append_segment (append_segment pass128 pass144) (append_segment pass160 pass176)) (append_segment (append_segment pass192 pass208) (append_segment pass224 (append_segment pass240 pass256))))) (append_segment (append_segment (append_segment (append_segment pass272 pass288) (append_segment pass304 pass320)) (append_segment (append_segment pass336 pass352) (append_segment pass368 pass384))) (append_segment (append_segment (append_segment pass400 pass416) (append_segment pass432 pass448)) (append_segment (append_segment pass464 pass480) (append_segment pass496 (append_segment pass512 pass528))))))

end Row246

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
