import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row358

private def oHint (j : Nat) : Nat := (if j < 518 then (if j < 416 then (if j < 405 then (if j < 404 then (if j = 403 then 0xcc13d1e2e13dfff8997d393846768e679d2 else 0) else (if j = 404 then 0xccd47216d243fff8557b3678e68e795f604 else 0)) else (if j < 406 then (if j = 405 then 0xcc9621e2f1463ff83d643c397642a3629be else 0) else (if j < 407 then (if j = 406 then 0xcad6e27ee34b3ff7c55639b8b64aba5ddcf else 0) else (if j = 407 then 0xcd552202f1467ff8296038b80606cf665ba else 0)))) else (if j < 419 then (if j < 417 then (if j = 416 then 0x32e84af52674d23ffd2ac45687b108f60bd else 0) else (if j < 418 then (if j = 417 then 0x36676b0d4579901ffd13b995e7b923fb4bf else 0) else (if j = 418 then 0x3fe51ae94d7fcf1e098ba9d7a7f131ffcb5 else 0))) else (if j < 511 then (if j = 419 then 0x39263b012a7dd27f4529b418379115ffcb7 else 0) else (if j < 512 then (if j = 511 then 0x8bb3b17308c104fbb65400751b78e5d09ab else 0) else (if j = 512 then 0x9b72f246ffae00898f4500796a6cd3d9998 else 0))))) else (if j < 589 then (if j < 586 then (if j < 584 then (if j = 518 then 0x8db4217717b8c9dabe540076eb68b5cf9c6 else 0) else (if j < 585 then (if j = 584 then 0x8b2bf3ee70b5801b3ae8296e99b59dc455a else 0) else (if j = 585 then 0x7e739006d1d5461d9e090471dbdd37cfd67 else 0))) else (if j < 587 then (if j = 586 then 0x8e313292cbbe801b1ec607f41ab92fd756a else 0) else (if j < 588 then (if j = 587 then 0x916ab61231a2017693ff25b09915c6dcce7 else 0) else (if j = 588 then 0x9b3033aeb5a840186f9a0b76d9e119dd565 else 0)))) else (if j < 593 then (if j < 591 then (if j = 589 then 0x74347006d2d794cdfcfc09ae9ce913b75c5 else 0) else (if j < 592 then (if j = 591 then 0x92f351e701b8856aae980076fafccdd41b7 else 0) else (if j = 592 then 0x8273019aaac98b49ba9f00738ba130df136 else 0))) else (if j < 594 then (if j = 593 then 0x9e6ed4b2a29c4415ebff11f6596d2edcd5c else 0) else (if j < 714 then (if j = 594 then 0x78f3f05aceca4ffaf23100731c2d0ddd941 else 0) else (if j = 714 then 0x7297eb432302a379f5604c6ca82d83ffc7d else 0))))))

private def uHint (j : Nat) : Nat := (if j < 501 then (if j < 491 then (if j < 487 then (if j < 397 then (if j = 384 then 0x800018824643f3e3427059292527ad8d8dc else 0) else (if j < 466 then (if j = 397 then 0x8004d98e8857ae7741027da7e56697e6801 else 0) else (if j = 466 then 0x8000180a5e54304322775b29153374908fd else 0))) else (if j < 488 then (if j = 487 then 0x8037965bff7115b4d21956bbc5f234ab489 else 0) else (if j < 490 then (if j = 488 then 0x8037e6c3ff6516e4ca1f573b262225ad48d else 0) else (if j = 490 then 0x80376647ff6c9585920357fb862a29a948e else 0)))) else (if j < 495 then (if j < 492 then (if j = 491 then 0x8037c73bff61d98479f7573bf61611afc8c else 0) else (if j < 493 then (if j = 492 then 0x803727dbff5a16e4721b54fad6560cb7080 else 0) else (if j = 493 then 0x8036e72fff5ed4b5721655faa66a18b2081 else 0))) else (if j < 496 then (if j = 495 then 0x80369623ff7157f47e185a3a86123bae873 else 0) else (if j < 497 then (if j = 496 then 0x8036163bff735404e62f58b9f62e43b046e else 0) else (if j = 497 then 0x8036b6efff6357b4921c58b9e65228b3075 else 0))))) else (if j < 621 then (if j < 510 then (if j < 502 then (if j = 501 then 0x80367683ff6956a5520258faa6562ab106d else 0) else (if j < 507 then (if j = 502 then 0x8035a747ff6654c4ba205639e6722bbbc52 else 0) else (if j = 507 then 0x8030761efd8293f78a5e62e766871ece801 else 0))) else (if j < 619 then (if j = 510 then 0x800124dd1772a12ffde3362ba5bf4eb28e0 else 0) else (if j < 620 then (if j = 619 then 0x8000191a7450f1143ded64eca531a5b71d5 else 0) else (if j = 620 then 0x800018927a65ab54660667ebb55db1b59c6 else 0)))) else (if j < 625 then (if j < 622 then (if j = 621 then 0x8000196e695d2f9445c96a2bb531a7b35dd else 0) else (if j < 623 then (if j = 622 then 0x8000186e3452f17581f65eebf58d95c9da8 else 0) else (if j = 623 then 0x8000183234497534de185c6c456195c9db9 else 0))) else (if j < 667 then (if j < 628 then (if j = 625 then 0x800017661b54b0d5e23959ab65d191d2d96 else 0) else (if j = 628 then 0x80001865ea487685d2075c6b459584cd1c0 else 0)) else (if j < 671 then (if j = 667 then 0x800019da734673a838b17960f4c74cca865 else 0) else (if j = 671 then 0x800018da2652b9b6dd068b5be4eb4791552 else 0))))))

private theorem pass000 :
    segment (fun k => checkPair 358 oHint uHint (358+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 358 oHint uHint (358+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 358 oHint uHint (358+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 358 oHint uHint (358+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 358 oHint uHint (358+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 358 oHint uHint (358+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 358 oHint uHint (358+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 358 oHint uHint (358+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 358 oHint uHint (358+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 358 oHint uHint (358+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 358 oHint uHint (358+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 358 oHint uHint (358+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 358 oHint uHint (358+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 358 oHint uHint (358+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 358 oHint uHint (358+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 358 oHint uHint (358+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 358 oHint uHint (358+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 358 oHint uHint (358+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 358 oHint uHint (358+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 358 oHint uHint (358+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 358 oHint uHint (358+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 358 oHint uHint (358+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 358 oHint uHint (358+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 358 oHint uHint (358+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 358 oHint uHint (358+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 358 oHint uHint (358+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 358 oHint uHint (358+k)) 416 9 := by
  decide +kernel


theorem checked : Rows 358 359 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment pass048 (append_segment pass064 pass080))) (append_segment (append_segment pass096 (append_segment pass112 pass128)) (append_segment (append_segment pass144 pass160) (append_segment pass176 pass192)))) (append_segment (append_segment (append_segment pass208 (append_segment pass224 pass240)) (append_segment (append_segment pass256 pass272) (append_segment pass288 pass304))) (append_segment (append_segment pass320 (append_segment pass336 pass352)) (append_segment (append_segment pass368 pass384) (append_segment pass400 pass416)))))

end Row358

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
