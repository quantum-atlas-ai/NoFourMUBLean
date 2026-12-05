import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row194

private def oHint (j : Nat) : Nat := (if j < 755 then (if j < 744 then (if j < 742 then (if j = 741 then 0x5416379f678617f3065f6ca46391407bbff else 0) else (if j < 743 then (if j = 742 then 0x5a94b7b73f855832ba9362e4c3c1557b7ff else 0) else (if j = 743 then 0x56d4e7a7658a9862da516924a371447fbff else 0))) else (if j < 753 then (if j < 752 then (if j = 744 then 0x561537ff528417a26a9068a423b54f7abff else 0) else (if j = 752 then 0x5a14e71b5f8b5933425165a5c395427d3ff else 0)) else (if j < 754 then (if j = 753 then 0x5954b6eb7c8e9a53920e6625d38138803ff else 0) else (if j = 754 then 0x5c5426377c935983c22964e7535d3b7d7ff else 0)))) else (if j < 759 then (if j < 757 then (if j < 756 then (if j = 755 then 0x60d3270f4591d8530a6f5d66d37d537dfff else 0) else (if j = 756 then 0x6053168b5a9319b31a5f5fa7d361457d7ff else 0)) else (if j < 758 then (if j = 757 then 0x5854a6f7759017f34a446a26433d3b7e3ff else 0) else (if j = 758 then 0x58d4e7a34c88d642d6956825437d5079bff else 0))) else (if j < 761 then (if j < 760 then (if j = 759 then 0x5c53b74f518d1792d68065669355457cbff else 0) else (if j = 760 then 0x6093267b6e92dae3961d5d674389447ffff else 0)) else (if j < 762 then (if j = 761 then 0x5cd3766391961af3bde863a7434d36817ff else 0) else (if j = 762 then 0x651225db7e979994221459a8c3614a7efff else 0)))))

private def uHint (j : Nat) : Nat := (if j < 329 then (if j < 285 then (if j < 261 then (if j < 245 then (if j < 203 then (if j < 202 then (if j = 195 then 0x803ff41eb2c9d749315d74a692de0287af2 else 0) else (if j = 202 then 0x803ff44a8fe6905a0d3c77a772aa04856eb else 0)) else (if j < 242 then (if j = 203 then 0x803ff29270f2156a792e7ce5928a0c86eec else 0) else (if j = 242 then 0x80001e7ca660e2a5a2a29e1ad5e25d80a02 else 0))) else (if j < 255 then (if j < 254 then (if j = 245 then 0x80001f14cb506106328e9e58c64a59855f9 else 0) else (if j = 254 then 0x80001f4444582466829f9e19c5ea6780a06 else 0)) else (if j < 256 then (if j = 255 then 0x80001f487b4ee516f2659fd7e64262855fa else 0) else (if j < 258 then (if j = 256 then 0x8004cffc834e6185dab09b5a965653845ee else 0) else (if j = 258 then 0x80050ffc4c4fe3c686939919d65e5f835f9 else 0))))) else (if j < 269 then (if j < 267 then (if j < 266 then (if j = 261 then 0x80001f2cdc4b628676639e17667a5f87df5 else 0) else (if j = 266 then 0x803ff58eddb4d909011a6d270319f285315 else 0)) else (if j < 268 then (if j = 267 then 0x803ff54eccafd8490d596ce8a2d5d78e305 else 0) else (if j = 268 then 0x803ff4c6bacf5399cd2b7068d291e28bb02 else 0))) else (if j < 281 then (if j < 271 then (if j = 269 then 0x803ff5e293bf9439ed3773a802fde583703 else 0) else (if j = 271 then 0x803ff45a82bed889f9657527d2b1d58e6f9 else 0)) else (if j < 283 then (if j = 281 then 0x800014f94ba462a8f6795e5ff7ddc3d0592 else 0) else (if j < 284 then (if j = 283 then 0x80001625cc909fb6baba672267d1cacd550 else 0) else (if j = 284 then 0x800014f9afa6e9b6524864241815b8ce93b else 0)))))) else (if j < 312 then (if j < 289 then (if j < 287 then (if j < 286 then (if j = 285 then 0x80001625bc9faa2566426622c819c2c6d5c else 0) else (if j = 286 then 0x803ff372a9f251dab4e874a7d255f08b700 else 0)) else (if j < 288 then (if j = 287 then 0x803ff4825bda91fad1477828a279d98b6f5 else 0) else (if j = 288 then 0x803ff402a7dc970a10f2762602c5fb8430e else 0))) else (if j < 291 then (if j < 290 then (if j = 289 then 0x803ff4ee77f60deaecde78e762a1f781b02 else 0) else (if j = 290 then 0x803ff5de7ed0d17adcfa73694299c987b13 else 0)) else (if j < 310 then (if j = 291 then 0x800016719693e316c299642237e5d1cc158 else 0) else (if j < 311 then (if j = 310 then 0x80001525f59be5876a2068244815bccc92b else 0) else (if j = 311 then 0x80001561fe939d6b31b76260d809c8cd56d else 0))))) else (if j < 316 then (if j < 314 then (if j < 313 then (if j = 312 then 0x800014d9caa6e757621763e4083db8ce134 else 0) else (if j = 313 then 0x8009546a728fa31ffc0b6ae0f7f5f0bd962 else 0)) else (if j < 315 then (if j = 314 then 0x800264b6718f270edc0167a2c855f0bf532 else 0) else (if j = 315 then 0x800e245e878aa10ffc2f6ea177f1f1b2d73 else 0))) else (if j < 318 then (if j < 317 then (if j = 316 then 0x800015a2399228ebf88866e2487a04ba538 else 0) else (if j = 317 then 0x800014da4296e98cfc53662258a9febed20 else 0)) else (if j < 319 then (if j = 318 then 0x8005a42a6b91a87ef80169224879f4bd531 else 0) else (if j < 324 then (if j = 319 then 0x8000143e838ce8eeb80167241889efc0111 else 0) else (if j = 324 then 0x800014724396e95c5c9867a2c8d201bc90f else 0))))))) else (if j < 616 then (if j < 519 then (if j < 429 then (if j < 415 then (if j < 330 then (if j = 329 then 0x800924ce788ce7ee94016b62a85df2b5d47 else 0) else (if j = 330 then 0x8000140e6296a9edb435662368ddf5c0905 else 0)) else (if j < 425 then (if j = 415 then 0x80001596685166e97a1d4d2874c671a3e14 else 0) else (if j = 425 then 0x803ffb1d63abda140e83b69b81d152d8e4b else 0))) else (if j < 486 then (if j < 440 then (if j = 429 then 0x803ff96953b518d4a6c8b51d61b149d6a4e else 0) else (if j = 440 then 0x803ff6c5b8cc993442bfab5ea1c969c9a6c else 0)) else (if j < 507 then (if j = 486 then 0x8037c5892d9d57c733b95e96c5fe315afff else 0) else (if j < 514 then (if j = 507 then 0x800018f2d4615e26c1d17123646646c4d9e else 0) else (if j = 514 then 0x800017b97692d19647a47718e7e218676e9 else 0))))) else (if j < 609 then (if j < 595 then (if j < 589 then (if j = 519 then 0x800018297f8917c577797a5997ce0d692da else 0) else (if j = 589 then 0x800016f540a54a08fb8c75d8d8222663ede else 0)) else (if j < 598 then (if j = 595 then 0x800017811c9c12d7ab7a789988121d61edd else 0) else (if j = 598 then 0x80001771448d14d667c474d897a61c6570b else 0))) else (if j < 611 then (if j < 610 then (if j = 609 then 0x8000198e286b6178759497a5d879958e955 else 0) else (if j = 610 then 0x800018da5c7fdb17e1c491a478cda489572 else 0)) else (if j < 612 then (if j = 611 then 0x8000193a5372dd4845ad94a558919f8cd5f else 0) else (if j < 615 then (if j = 612 then 0x800018c63c861a28e19f9163b8c9988dd7b else 0) else (if j = 615 then 0x800019d26e7d9b077599956508959e88570 else 0)))))) else (if j < 644 then (if j < 639 then (if j < 637 then (if j < 636 then (if j = 616 then 0x800019b243781ef8496f95e5d8858b8d168 else 0) else (if j = 636 then 0x800018ae7776e3b6f58d7be5783da399da4 else 0)) else (if j < 638 then (if j = 637 then 0x8000190e5f8060f769767da53895ae9718c else 0) else (if j = 638 then 0x800018f28a6b27c7bd2577e3f829d09b99d else 0))) else (if j < 641 then (if j < 640 then (if j = 639 then 0x80001882746768d7f54676a3a811caa119d else 0) else (if j = 640 then 0x800019564d732368993979e3e879da9c975 else 0)) else (if j < 642 then (if j = 641 then 0x8000188a3f78e378118179a46861bb9f585 else 0) else (if j < 643 then (if j = 642 then 0x8000190a4d791f4711d77fa6784d9799190 else 0) else (if j = 643 then 0x8000191627805f58159a7da5089db79ad74 else 0))))) else (if j < 711 then (if j < 707 then (if j < 645 then (if j = 644 then 0x800019723f811b66fdee83271885939497f else 0) else (if j = 645 then 0x8000196a746fe1a70d9a7ea5a835a9969a1 else 0)) else (if j < 708 then (if j = 707 then 0x8000183e7483a0a681c57ce6b8698b965a5 else 0) else (if j < 709 then (if j = 708 then 0x800018fe4689da7735e08066f8c19892183 else 0) else (if j = 709 then 0x8000182e3f83def73de97ce678759699d8d else 0)))) else (if j < 750 then (if j < 749 then (if j = 711 then 0x803836bd4c813ad67db25518d77bff7b152 else 0) else (if j = 749 then 0x802e2c1001a2ea05ea51681e493af47a94a else 0)) else (if j < 751 then (if j = 750 then 0x802e2de8017aecc5f24e649e38fefd7a95c else 0) else (if j < 775 then (if j = 751 then 0x80326d5c0181aff59a385e9c89334e7813c else 0) else (if j = 775 then 0x8037d6c9ab72b9f641a754d837afff7795e else 0))))))))

private theorem pass000 :
    segment (fun k => checkPair 194 oHint uHint (194+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 194 oHint uHint (194+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 194 oHint uHint (194+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 194 oHint uHint (194+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 194 oHint uHint (194+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 194 oHint uHint (194+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 194 oHint uHint (194+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 194 oHint uHint (194+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 194 oHint uHint (194+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 194 oHint uHint (194+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 194 oHint uHint (194+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 194 oHint uHint (194+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 194 oHint uHint (194+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 194 oHint uHint (194+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 194 oHint uHint (194+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 194 oHint uHint (194+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 194 oHint uHint (194+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 194 oHint uHint (194+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 194 oHint uHint (194+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 194 oHint uHint (194+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 194 oHint uHint (194+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 194 oHint uHint (194+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 194 oHint uHint (194+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 194 oHint uHint (194+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 194 oHint uHint (194+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 194 oHint uHint (194+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 194 oHint uHint (194+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 194 oHint uHint (194+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 194 oHint uHint (194+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 194 oHint uHint (194+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 194 oHint uHint (194+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 194 oHint uHint (194+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 194 oHint uHint (194+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 194 oHint uHint (194+k)) 528 16 := by
  decide +kernel


private theorem pass544 :
    segment (fun k => checkPair 194 oHint uHint (194+k)) 544 16 := by
  decide +kernel


private theorem pass560 :
    segment (fun k => checkPair 194 oHint uHint (194+k)) 560 16 := by
  decide +kernel


private theorem pass576 :
    segment (fun k => checkPair 194 oHint uHint (194+k)) 576 13 := by
  decide +kernel


theorem checked : Rows 194 195 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 pass048)) (append_segment (append_segment pass064 pass080) (append_segment pass096 (append_segment pass112 pass128)))) (append_segment (append_segment (append_segment pass144 pass160) (append_segment pass176 pass192)) (append_segment (append_segment pass208 pass224) (append_segment pass240 (append_segment pass256 pass272))))) (append_segment (append_segment (append_segment (append_segment pass288 pass304) (append_segment pass320 pass336)) (append_segment (append_segment pass352 pass368) (append_segment pass384 (append_segment pass400 pass416)))) (append_segment (append_segment (append_segment pass432 pass448) (append_segment pass464 (append_segment pass480 pass496))) (append_segment (append_segment pass512 pass528) (append_segment pass544 (append_segment pass560 pass576))))))

end Row194

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
