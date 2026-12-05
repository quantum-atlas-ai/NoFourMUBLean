import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row138

private def oHint (j : Nat) : Nat := (if j < 743 then (if j < 147 then (if j < 144 then (if j < 140 then (if j = 139 then 0x5feffd9e196f137b9cb5a1d7a3f109ffe07 else 0) else (if j < 141 then (if j = 140 then 0x6071ee32276fd25b789c9f9a2380f9ffe16 else 0) else (if j = 141 then 0x62709e3a1d6e130ac8c99b9ae3b8f1ffe12 else 0))) else (if j < 145 then (if j = 144 then 0x5b705d920b77923bf0a5ab96f39901ffe0a else 0) else (if j < 146 then (if j = 145 then 0x55efbdc1ed79952b1cb9b1d6d39ce1ffe12 else 0) else (if j = 146 then 0x5cf0be220d77521b14b9a519d364edffe17 else 0)))) else (if j < 150 then (if j < 148 then (if j = 147 then 0x5bef6df1f474144af0d1a89983b4e0ffe07 else 0) else (if j < 149 then (if j = 148 then 0x5bb02e220c7115ca58c8a399b3b8d8ffe20 else 0) else (if j = 149 then 0x58713e65f779531af8b2addaa320ceffe18 else 0))) else (if j < 741 then (if j = 150 then 0x57af9e31d67a537aa0ecaed9e344cfffe16 else 0) else (if j < 742 then (if j = 741 then 0x5094a78b788117b296886b668408f97ebff else 0) else (if j = 742 then 0x579377b74b7fd7c25eba6166e441107d7ff else 0))))) else (if j < 756 then (if j < 753 then (if j < 744 then (if j = 743 then 0x5393178f7686984256796666e3f4fd82fff else 0) else (if j < 752 then (if j = 744 then 0x5313a7f7607e1761f6be6665f41d107e7ff else 0) else (if j = 752 then 0x5613970b718658e2ea7264e84424f27e7ff else 0))) else (if j < 754 then (if j = 753 then 0x559336cb928ada33322864a8941ce481fff else 0) else (if j < 755 then (if j = 754 then 0x5852c60b948f99337243646a53fce27dfff else 0) else (if j = 755 then 0x5dd1c707538e97d2b68e5b69941d057e3ff else 0)))) else (if j < 759 then (if j < 757 then (if j = 756 then 0x5c11e6776f8d5932da7e602ab404ed7d3ff else 0) else (if j < 758 then (if j = 757 then 0x5512e6cf8a8cd7d2ca6867e903c8ec803ff else 0) else (if j = 758 then 0x55d35797598415e25ec266a783ed0c7c3ff else 0))) else (if j < 761 then (if j < 760 then (if j = 759 then 0x5892173b6287973266ab642943ccf87f3ff else 0) else (if j = 760 then 0x5cd1e663848eda835a325c6a443ceb7ffff else 0)) else (if j < 762 then (if j = 761 then 0x5991a62bab93db1355fd60ea83f8de82bff else 0) else (if j = 762 then 0x6190b5ab9893d913f228586c4408ed7f7ff else 0))))))

private def uHint (j : Nat) : Nat := (if j < 424 then (if j < 283 then (if j < 195 then (if j < 182 then (if j < 178 then (if j < 176 then (if j = 172 then 0x803fffa92858e2e342844b6fe9fd51915b8 else 0) else (if j = 176 then 0x803c6ffd5c2fdd448ae656b1e9a562825aa else 0)) else (if j < 180 then (if j = 178 then 0x803ffe6d93361e2592ad50725a394c8659e else 0) else (if j < 181 then (if j = 180 then 0x803ffee1a0301c850ad54c33e9e1637e5b6 else 0) else (if j = 181 then 0x803ffe219b2760e67a8e4bf2da516e7c1aa else 0)))) else (if j < 185 then (if j < 184 then (if j = 182 then 0x803fff3d1939e2d542aa55f43a393b7e99a else 0) else (if j = 184 then 0x803ffcfd534b22f6128950f559d55e72dc2 else 0)) else (if j < 186 then (if j = 185 then 0x803ffe7d723ce415665c52325a6d447f1ae else 0) else (if j < 187 then (if j = 186 then 0x803ffc71446061a5b6925833a9c53582db0 else 0) else (if j = 187 then 0x803ffc10c86be1f64acd59b5a9293d811af else 0))))) else (if j < 269 then (if j < 254 then (if j < 202 then (if j = 195 then 0x803ff462c8ba5749a9576da8d521987171a else 0) else (if j = 202 then 0x803ff48aa5da0fca8533712984f19d6d714 else 0)) else (if j < 266 then (if j = 254 then 0x80001f104d58a3b6b69e9f97a752506ea23 else 0) else (if j < 268 then (if j = 266 then 0x803ff60af2a419397d096629653d8770b3b else 0) else (if j = 268 then 0x803ff542cbc193aa311a69ab44ed7473f28 else 0)))) else (if j < 280 then (if j < 277 then (if j = 269 then 0x803ff66aa5add45a692b6daa7541786cf29 else 0) else (if j < 279 then (if j = 277 then 0x80001605c09cd54856e065a299b9c1ae558 else 0) else (if j = 279 then 0x8000151db5ab24a6467f66a47a01a4ae142 else 0))) else (if j < 281 then (if j = 280 then 0x800014d5d0ad1fb7d65a65e49a19aaae135 else 0) else (if j < 282 then (if j = 281 then 0x8000155159a8a2e866686021d8d5c1c096b else 0) else (if j = 282 then 0x800015fd989ee2b586e1672329c9aead95e else 0)))))) else (if j < 310 then (if j < 288 then (if j < 285 then (if j < 284 then (if j = 283 then 0x80001669da9620f64e936a6339bdb7aa555 else 0) else (if j = 284 then 0x8000153dbeaceb35ee1867e51a05a4ab93a else 0)) else (if j < 286 then (if j = 285 then 0x80001661c8a66b54f21a6963d9c5b0a8d57 else 0) else (if j < 287 then (if j = 286 then 0x803ff3babde8919b1cd36de9e4ad8873329 else 0) else (if j = 287 then 0x803ff4f267cbd1fb453d722b04dd6a73319 else 0)))) else (if j < 291 then (if j < 289 then (if j = 288 then 0x803ff452bdce970a8ce26fa814f1946eb35 else 0) else (if j < 290 then (if j = 289 then 0x803ff5528ce98d7b60cd72e974d9916a729 else 0) else (if j = 290 then 0x803ff67e8dc0d1bb48e56dabd4ed5a70736 else 0))) else (if j < 292 then (if j = 291 then 0x800016b5a399a4565a70676309c9bdaa15c else 0) else (if j < 309 then (if j = 292 then 0x803c8ffd796c95a8c547f260296d8a31581 else 0) else (if j = 309 then 0x800014bdea9f5eb8427169a479d5b1ae133 else 0))))) else (if j < 317 then (if j < 313 then (if j < 312 then (if j = 310 then 0x8000155a07a0e6973dee6ba529edaba9931 else 0) else (if j = 312 then 0x80001515dbac68b721e0676529fda8ad931 else 0)) else (if j < 314 then (if j = 313 then 0x8008349a7c93241f60016be1c905eda8560 else 0) else (if j < 315 then (if j = 314 then 0x800034f27f94a7ddf00169641995eca5130 else 0) else (if j = 315 then 0x800c144e968e618ffc116ea218e1eca356d else 0)))) else (if j < 329 then (if j < 318 then (if j = 317 then 0x80001546499b692bb07e69a369d1fca112d else 0) else (if j < 324 then (if j = 318 then 0x800374367797a86e74016a234999f1a712c else 0) else (if j = 324 then 0x800014ce469c27ab44cf6b63a9e6019f120 else 0))) else (if j < 330 then (if j = 329 then 0x8006d4c28392a6be70016c63695deda2546 else 0) else (if j < 423 then (if j = 330 then 0x8000144e659ce70cf06e69e429ddf5a4915 else 0) else (if j = 423 then 0x803ffa71e3afd6a2fa93b89c14b118bd222 else 0))))))) else (if j < 612 then (if j < 516 then (if j < 434 then (if j < 427 then (if j < 426 then (if j = 424 then 0x803ff93dbaa35bb372cdb59d34c0fdbde32 else 0) else (if j = 426 then 0x803ff9699ec11473f6b7b49db4a529b7e21 else 0)) else (if j < 430 then (if j = 427 then 0x803ffa5d57d7965262abafdcf47140bb627 else 0) else (if j < 432 then (if j = 430 then 0x803ffa4d19c01ba3c2a4ac9d149d38baa34 else 0) else (if j = 432 then 0x803ff9ad2fcd15350696ac9e44a555b2a21 else 0)))) else (if j < 482 then (if j < 435 then (if j = 434 then 0x803ff9f539d4d7c30aada59eb4a15ebb60a else 0) else (if j < 481 then (if j = 435 then 0x803ff920d8d29a948ac2a35f94a95bb5e1f else 0) else (if j = 481 then 0x8037e5b536a158c667b55b9726ca09597ff else 0))) else (if j < 485 then (if j = 482 then 0x80379634f98e9c173bb45d96d6e9fc5a7ff else 0) else (if j < 511 then (if j = 485 then 0x8037a5052d92db475fc06056e6d202577ff else 0) else (if j = 511 then 0x800017a98d97dd16dea18199f996004cec0 else 0))))) else (if j < 592 then (if j < 584 then (if j < 518 then (if j = 516 then 0x800017e9748ba08602da809a095e044c6d1 else 0) else (if j = 518 then 0x8000180d8d966435b665849a89b2054caa2 else 0)) else (if j < 586 then (if j = 584 then 0x800015a981b18f4d3a077e59e9c2054aac1 else 0) else (if j < 591 then (if j = 586 then 0x8000172d789ddb791a47821aa9a202496ba else 0) else (if j = 591 then 0x800017d96f98e3973e2f851b19b60648ea2 else 0)))) else (if j < 609 then (if j < 594 then (if j = 592 then 0x800016b137a9d7089adc7d18a952064cef2 else 0) else (if j < 608 then (if j = 594 then 0x8000171d339a17575f4f7ad8d932044b308 else 0) else (if j = 608 then 0x800018b628815ea841ab96e229d9867999b else 0))) else (if j < 610 then (if j = 609 then 0x8000198e0975a12869929be279ad847a98b else 0) else (if j < 611 then (if j = 610 then 0x800018b2558cd97799cb95a0c9f590769af else 0) else (if j = 611 then 0x80001922447e5c0815b29861b9c18e79599 else 0)))))) else (if j < 644 then (if j < 638 then (if j < 616 then (if j < 615 then (if j = 612 then 0x8000188a2b93d8b8d9a194e029e9847c1b7 else 0) else (if j = 615 then 0x800019ce6b8a5986fd9e99a159c98974dae else 0)) else (if j < 636 then (if j = 616 then 0x800019a632845e6815689a2269b976799a0 else 0) else (if j < 637 then (if j = 636 then 0x8000189e867f2256599679e6f98d6b7fddd else 0) else (if j = 637 then 0x8000191270895f56d17b7be6a9d1777d5c7 else 0)))) else (if j < 641 then (if j < 639 then (if j = 638 then 0x800018f6a172e687352074a5397d9b811dd else 0) else (if j < 640 then (if j = 639 then 0x80001862856e27f7754b73a4e95998879da else 0) else (if j = 640 then 0x8000195a5f7b61b8293876e509b5a982db6 else 0))) else (if j < 642 then (if j = 641 then 0x800018624a80a247958f77a5a99d8985dc0 else 0) else (if j < 643 then (if j = 642 then 0x800018fa59819da67de67e67f991607edc8 else 0) else (if j = 643 then 0x800019063388ddb795a77be659cd84819af else 0))))) else (if j < 654 then (if j < 646 then (if j < 645 then (if j = 644 then 0x800019724d8a596665fc82a8a9c15c7adb7 else 0) else (if j = 645 then 0x8000197287786006719f7c672965737e9d9 else 0)) else (if j < 650 then (if j = 646 then 0x8000179539ad282849998e9b7a2de440e95 else 0) else (if j < 651 then (if j = 650 then 0x800017514aa9a4e929a38cdb8a09ea4229a else 0) else (if j = 651 then 0x800017e541ab64b7bddd8fdb5a51e64028a else 0)))) else (if j < 708 then (if j < 657 then (if j = 654 then 0x800016e56daae269e58e8a9a9a1dec45e9c else 0) else (if j < 707 then (if j = 657 then 0x800016cd5db1194ba5a989dada05f2442a0 else 0) else (if j = 707 then 0x80001826828c1f35e9d37ba859b1537cddb else 0))) else (if j < 709 then (if j = 708 then 0x800018fa5692d866adee7f6899d1657adb6 else 0) else (if j < 751 then (if j = 709 then 0x800017fa4a8bdd86b5fe7be7f9ad61805c3 else 0) else (if j = 751 then 0x8030add8017cee85ae3d5e9b09933a6858c else 0))))))))

private theorem pass000 :
    segment (fun k => checkPair 138 oHint uHint (138+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 138 oHint uHint (138+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 138 oHint uHint (138+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 138 oHint uHint (138+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 138 oHint uHint (138+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 138 oHint uHint (138+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 138 oHint uHint (138+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 138 oHint uHint (138+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 138 oHint uHint (138+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 138 oHint uHint (138+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 138 oHint uHint (138+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 138 oHint uHint (138+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 138 oHint uHint (138+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 138 oHint uHint (138+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 138 oHint uHint (138+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 138 oHint uHint (138+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 138 oHint uHint (138+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 138 oHint uHint (138+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 138 oHint uHint (138+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 138 oHint uHint (138+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 138 oHint uHint (138+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 138 oHint uHint (138+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 138 oHint uHint (138+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 138 oHint uHint (138+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 138 oHint uHint (138+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 138 oHint uHint (138+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 138 oHint uHint (138+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 138 oHint uHint (138+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 138 oHint uHint (138+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 138 oHint uHint (138+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 138 oHint uHint (138+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 138 oHint uHint (138+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 138 oHint uHint (138+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 138 oHint uHint (138+k)) 528 16 := by
  decide +kernel


private theorem pass544 :
    segment (fun k => checkPair 138 oHint uHint (138+k)) 544 16 := by
  decide +kernel


private theorem pass560 :
    segment (fun k => checkPair 138 oHint uHint (138+k)) 560 16 := by
  decide +kernel


private theorem pass576 :
    segment (fun k => checkPair 138 oHint uHint (138+k)) 576 16 := by
  decide +kernel


private theorem pass592 :
    segment (fun k => checkPair 138 oHint uHint (138+k)) 592 16 := by
  decide +kernel


private theorem pass608 :
    segment (fun k => checkPair 138 oHint uHint (138+k)) 608 16 := by
  decide +kernel


private theorem pass624 :
    segment (fun k => checkPair 138 oHint uHint (138+k)) 624 16 := by
  decide +kernel


private theorem pass640 :
    segment (fun k => checkPair 138 oHint uHint (138+k)) 640 5 := by
  decide +kernel


theorem checked : Rows 138 139 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 (append_segment pass048 pass064))) (append_segment (append_segment pass080 pass096) (append_segment pass112 (append_segment pass128 pass144)))) (append_segment (append_segment (append_segment pass160 pass176) (append_segment pass192 (append_segment pass208 pass224))) (append_segment (append_segment pass240 pass256) (append_segment pass272 (append_segment pass288 pass304))))) (append_segment (append_segment (append_segment (append_segment pass320 pass336) (append_segment pass352 (append_segment pass368 pass384))) (append_segment (append_segment pass400 pass416) (append_segment pass432 (append_segment pass448 pass464)))) (append_segment (append_segment (append_segment pass480 pass496) (append_segment pass512 (append_segment pass528 pass544))) (append_segment (append_segment pass560 (append_segment pass576 pass592)) (append_segment pass608 (append_segment pass624 pass640))))))

end Row138

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
