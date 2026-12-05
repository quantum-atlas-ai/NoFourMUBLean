import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row218

private def oHint (j : Nat) : Nat := (if j < 480 then (if j < 402 then (if j < 400 then (if j < 399 then (if j = 398 then 0x4816058ccdaef5e851ac3f9cbffeab35db1 else 0) else (if j = 399 then 0x45d675fce2a0b738b9873adceffec335da8 else 0)) else (if j < 401 then (if j = 400 then 0x46d4d634e19cf8c9055f369cfffee1309ae else 0) else (if j = 401 then 0x49549660f48ffa58f95f33dd8ffece325ba else 0))) else (if j < 478 then (if j < 477 then (if j = 402 then 0x4854e538cfaff608b99f3f5ccffec330dac else 0) else (if j = 477 then 0x4cd435e8cea1f84821af3a1ddffe99345cb else 0)) else (if j < 479 then (if j = 478 then 0x495415e8c0a837187da03b5daffebd315b2 else 0) else (if j = 479 then 0x4e93c524d4aab7e85dad3ddd4ffe9e30dce else 0)))) else (if j < 484 then (if j < 482 then (if j < 481 then (if j = 480 then 0x4e52f5c8d2a2f968bd78359d8ffec32d1d4 else 0) else (if j = 481 then 0x4c53a55cacb4361821cc431d9ffe98329b4 else 0)) else (if j < 483 then (if j = 482 then 0x519155d09fa8b8e84db539debffea52c5d3 else 0) else (if j = 483 then 0x4c52a5f4cd9c7918c98e381e6ffec42d9ba else 0))) else (if j < 486 then (if j < 485 then (if j = 484 then 0x5311c59cc3a1b9a841b1399ecffe972d5dd else 0) else (if j = 485 then 0x505194ecabb5777885b63f1ddffeb2299ca else 0)) else (if j < 710 then (if j = 486 then 0x52124518b4af77a7f5db431e5ffe7c309cd else 0) else (if j = 710 then 0x281d328376ef837b0d40007f6f94cc9a0eb else 0)))))

private def uHint (j : Nat) : Nat := (if j < 493 then (if j < 365 then (if j < 288 then (if j < 269 then (if j < 267 then (if j < 266 then (if j = 264 then 0x80001c5a935120d5959e7930353a1f8ad81 else 0) else (if j = 266 then 0x800018f9f455e5c8021a755fd8364081dda else 0)) else (if j < 268 then (if j = 267 then 0x800018b1b85ea747ae426e5ea88e4b801ee else 0) else (if j = 268 then 0x800017ddb476a4b8162c675e686e5e835f8 else 0))) else (if j < 278 then (if j < 271 then (if j = 269 then 0x8000188dc75ca4d892326d9f384642851f0 else 0) else (if j = 271 then 0x80001729786e2828965f625c28aa6a85e09 else 0)) else (if j < 286 then (if j = 278 then 0x8000163e3a8049ca37089d6058d5236b280 else 0) else (if j < 287 then (if j = 286 then 0x80001615a994e2f8e2195ddce8567e88209 else 0) else (if j = 287 then 0x800016b56c8364a9064e5c1cc8827088a12 else 0))))) else (if j < 358 then (if j < 290 then (if j < 289 then (if j = 288 then 0x8000169dcb7aa498e623665d78326a88df7 else 0) else (if j = 289 then 0x8000169db98d60295616619e381a648aa03 else 0)) else (if j < 354 then (if j = 290 then 0x8000187d967264c8da00655ed88e51855f5 else 0) else (if j < 356 then (if j = 354 then 0x8038ebea186819ecac85ffd108454384589 else 0) else (if j = 356 then 0x80388d6dd5651ae6f5d2ffd2187d4a7fd79 else 0)))) else (if j < 361 then (if j < 360 then (if j = 358 then 0x80391c2a1f64552a9d4effcfd84d4f88580 else 0) else (if j = 360 then 0x8000191ad6940f058642a41dbaccf04cebd else 0)) else (if j < 362 then (if j = 361 then 0x80001a8a7f958c753276a25ddb04f147eca else 0) else (if j < 363 then (if j = 362 then 0x80001936699dd3255e4a9ede6abcff4debb else 0) else (if j = 363 then 0x8000176eb89495464e339f9e2a5d0d532b0 else 0)))))) else (if j < 471 then (if j < 371 then (if j < 367 then (if j < 366 then (if j = 365 then 0x8000195a9096d2045a8aa35f1ac0e34a6c6 else 0) else (if j = 366 then 0x8000190a908d51868e3e9f1dba81184feb2 else 0)) else (if j < 368 then (if j = 367 then 0x80001a525d8f9364de65a05eaaacfa4d2bd else 0) else (if j < 369 then (if j = 368 then 0x800018767b9092f60e749f5e5a790b4e2bc else 0) else (if j = 369 then 0x80001a163f905224dea4a09efab0f6492c9 else 0)))) else (if j < 377 then (if j < 376 then (if j = 371 then 0x800018ce15a5d704d27f9c9faa8cff4dabc else 0) else (if j = 376 then 0x800018c66a9257f5424d9e1fca450952aa8 else 0)) else (if j < 378 then (if j = 377 then 0x800019ee49979653b28fa0608a8cea4c6ba else 0) else (if j < 387 then (if j = 378 then 0x8000186a5692d685428d9c620a1d094f2a1 else 0) else (if j = 387 then 0x80358709d3e6d429952675d44ffd855c9ee else 0))))) else (if j < 487 then (if j < 474 then (if j < 472 then (if j = 471 then 0x8035c6c5f0e892c92d427693bffd7e5f1f1 else 0) else (if j = 472 then 0x8036272582e412fad94074152ffd965a1e1 else 0)) else (if j < 475 then (if j = 474 then 0x803686bdcae7140a2d1e76941ffd865c5ee else 0) else (if j < 476 then (if j = 475 then 0x8035f62dbce3d5f9f94c7953bffd825e1e6 else 0) else (if j = 476 then 0x803646d5a2e253e9c96e78d50ffd7f5ddd8 else 0)))) else (if j < 489 then (if j < 488 then (if j = 487 then 0x800018e1539d24b6ae0564cf58ba748fa9c else 0) else (if j = 488 then 0x800018d9a28ba4468e0c6b0fa87e739028b else 0)) else (if j < 490 then (if j = 489 then 0x800019d5378c660721f4640f88727591ea3 else 0) else (if j < 492 then (if j = 490 then 0x800017956391e5f839ff63d1c88a7791e78 else 0) else (if j = 492 then 0x80001a01697ce6a5e6376b8e783e738f6af else 0))))))) else (if j < 628 then (if j < 565 then (if j < 501 then (if j < 496 then (if j < 495 then (if j = 493 then 0x800018458a7be4f7ae3468d1384e6d91a87 else 0) else (if j = 495 then 0x800017c9608ea856ba37685018967d8d28b else 0)) else (if j < 497 then (if j = 496 then 0x8000179980912386ee5a6890789e678e693 else 0) else (if j < 499 then (if j = 497 then 0x80001825aa7827768a496e10384e778e686 else 0) else (if j = 499 then 0x800017cd1a8aa6d82e49625178766e90a95 else 0)))) else (if j < 562 then (if j < 502 then (if j = 501 then 0x800016d9677d693846436692685e7b90272 else 0) else (if j = 502 then 0x80001835577867d6e6796a5078426d8dea1 else 0)) else (if j < 563 then (if j = 562 then 0x800019e60548e0f6c2a563dac5f251902bb else 0) else (if j < 564 then (if j = 563 then 0x800017b9b05ce4d84a94669a26b22791aaf else 0) else (if j = 564 then 0x80001805fe412597d2b6621b0676428e6b5 else 0))))) else (if j < 570 then (if j < 567 then (if j < 566 then (if j = 565 then 0x80001816005ba4f79a5c665b06623d90aa4 else 0) else (if j = 566 then 0x800015de0d5c64f94670639ba70a0f922a4 else 0)) else (if j < 568 then (if j = 567 then 0x800019de47551d670a5a639b96024891ead else 0) else (if j < 569 then (if j = 568 then 0x8000172235662338362f665c06962491e9a else 0) else (if j = 569 then 0x800018020c6020283269659b468e2292eab else 0)))) else (if j < 572 then (if j < 571 then (if j = 570 then 0x80001809ce5d2816b6936a9a863e458d2ab else 0) else (if j = 571 then 0x8000173dd57124f7ea526adb16921e91aa0 else 0)) else (if j < 573 then (if j = 572 then 0x80001899d95823570aad681ab636378eebb else 0) else (if j < 574 then (if j = 573 then 0x8000195a006823463e4c6b1b05e24b902a6 else 0) else (if j = 574 then 0x800018ba4053e316a26f649d35e24d8eaa0 else 0)))))) else (if j < 687 then (if j < 680 then (if j < 676 then (if j < 672 then (if j = 628 then 0x800018ed3859f316b24c8ed8cba1835a663 else 0) else (if j = 672 then 0x8000175dfb74573a3a51914f58d59fa5262 else 0)) else (if j < 677 then (if j = 676 then 0x80001781b787d48a52618e8d492997a8274 else 0) else (if j < 679 then (if j = 677 then 0x80001a05658495c9265d89cce9a59ba427a else 0) else (if j = 679 then 0x80001a4934829839724a890d99a98da6a75 else 0)))) else (if j < 683 then (if j < 682 then (if j = 680 then 0x80001d48ad8596582e77834b3a458ea628b else 0) else (if j = 682 then 0x8000184d6e931709d6468a0df96593a7275 else 0)) else (if j < 684 then (if j = 683 then 0x80001961529514a93e5f880c79a99aa5a82 else 0) else (if j < 685 then (if j = 684 then 0x8000affc1e785ae7a26e7f4c2a8987a5685 else 0) else (if j = 685 then 0x80001af0dc9195f9566885cb99f188a9e89 else 0))))) else (if j < 717 then (if j < 714 then (if j < 713 then (if j = 687 then 0x800018d9249f14c9d26086cbf9b18daa288 else 0) else (if j = 713 then 0x80011ffc4e7cd986d2757dcc1aa190a2689 else 0)) else (if j < 715 then (if j = 714 then 0x800a9ffc78649ee7024e7bd24a15ab9925a else 0) else (if j < 716 then (if j = 715 then 0x80001d6c6f9254286e8c7fc99a7189aa29d else 0) else (if j = 716 then 0x80001e08408cd7687a76810a7a8580aa28d else 0)))) else (if j < 719 then (if j < 718 then (if j = 717 then 0x80001e30538a99a7fa5f7e8c1a8586a5a8a else 0) else (if j = 718 then 0x8004cffc2e76d9a78e7c7b0d2a6997a3686 else 0)) else (if j < 723 then (if j = 719 then 0x80001ddc619114d83a857b0b8a8d8aa8a8e else 0) else (if j < 778 then (if j = 723 then 0x80060ffc5f6b5cc76a527a0faa659b9e672 else 0) else (if j = 778 then 0x8000183d69542676633d8be957264e589be else 0))))))))

private theorem pass000 :
    segment (fun k => checkPair 218 oHint uHint (218+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 218 oHint uHint (218+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 218 oHint uHint (218+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 218 oHint uHint (218+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 218 oHint uHint (218+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 218 oHint uHint (218+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 218 oHint uHint (218+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 218 oHint uHint (218+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 218 oHint uHint (218+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 218 oHint uHint (218+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 218 oHint uHint (218+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 218 oHint uHint (218+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 218 oHint uHint (218+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 218 oHint uHint (218+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 218 oHint uHint (218+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 218 oHint uHint (218+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 218 oHint uHint (218+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 218 oHint uHint (218+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 218 oHint uHint (218+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 218 oHint uHint (218+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 218 oHint uHint (218+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 218 oHint uHint (218+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 218 oHint uHint (218+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 218 oHint uHint (218+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 218 oHint uHint (218+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 218 oHint uHint (218+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 218 oHint uHint (218+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 218 oHint uHint (218+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 218 oHint uHint (218+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 218 oHint uHint (218+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 218 oHint uHint (218+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 218 oHint uHint (218+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 218 oHint uHint (218+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 218 oHint uHint (218+k)) 528 16 := by
  decide +kernel


private theorem pass544 :
    segment (fun k => checkPair 218 oHint uHint (218+k)) 544 16 := by
  decide +kernel


private theorem pass560 :
    segment (fun k => checkPair 218 oHint uHint (218+k)) 560 5 := by
  decide +kernel


theorem checked : Rows 218 219 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 pass048)) (append_segment (append_segment pass064 pass080) (append_segment pass096 (append_segment pass112 pass128)))) (append_segment (append_segment (append_segment pass144 pass160) (append_segment pass176 pass192)) (append_segment (append_segment pass208 pass224) (append_segment pass240 (append_segment pass256 pass272))))) (append_segment (append_segment (append_segment (append_segment pass288 pass304) (append_segment pass320 pass336)) (append_segment (append_segment pass352 pass368) (append_segment pass384 (append_segment pass400 pass416)))) (append_segment (append_segment (append_segment pass432 pass448) (append_segment pass464 pass480)) (append_segment (append_segment pass496 pass512) (append_segment pass528 (append_segment pass544 pass560))))))

end Row218

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
