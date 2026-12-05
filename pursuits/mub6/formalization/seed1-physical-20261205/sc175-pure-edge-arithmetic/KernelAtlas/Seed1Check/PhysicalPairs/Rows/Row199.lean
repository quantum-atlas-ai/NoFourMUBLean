import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row199

private def oHint (j : Nat) : Nat := (if j < 596 then (if j < 517 then (if j < 515 then (if j < 514 then (if j = 513 then 0xc3d8091b572759d6928e5569d32a11ffd48 else 0) else (if j = 514 then 0xc39808c7712b564672b95868f2b617ffd62 else 0)) else (if j < 516 then (if j = 515 then 0xc459b95363211d65ae8e57e9731a11ffd4a else 0) else (if j = 516 then 0xc61b39bb4c1be2c5ae48586b23b5ffffd18 else 0))) else (if j < 589 then (if j < 519 then (if j = 517 then 0xc4dc39974a251f15a66c5c6a0385f7ffd2d else 0) else (if j = 519 then 0xc298e8db80201a6666955767a2d221ffd6c else 0)) else (if j < 595 then (if j = 589 then 0xc41858874a3cce27fec65ae9f2e1feffd4f else 0) else (if j = 595 then 0xc29a58df433153176abd5ce85341faffd4f else 0)))) else (if j < 778 then (if j < 766 then (if j < 598 then (if j = 596 then 0xc59ab9076331d965ee8d5b6a72fa02ffd40 else 0) else (if j = 598 then 0xc399a9036320d826dea959a7932216ffd58 else 0)) else (if j < 767 then (if j = 766 then 0x6ecb56bfff32ce1a6e16c4e09304e769bbf else 0) else (if j = 767 then 0x7a88b70fff2b903b95b1d760a2c8ac74796 else 0))) else (if j < 780 then (if j < 779 then (if j = 778 then 0x72895703ff354cca7a0ccfa11300d863bb4 else 0) else (if j = 779 then 0x7f4a169fff31ce8b85d7d3602294c97978c else 0)) else (if j < 781 then (if j = 780 then 0x830676f3ff33cceb81d0e5212284ae6d781 else 0) else (if j < 782 then (if j = 781 then 0x778a6753ff39ced9b1f6c99ee2c8f46f3b3 else 0) else (if j = 782 then 0x8848074fff374f7aadb8dedea24cce79f81 else 0))))))

private def uHint (j : Nat) : Nat := (if j < 441 then (if j < 309 then (if j < 213 then (if j < 210 then (if j < 208 then (if j = 207 then 0x803ff4b29fc05c384963681ee48ea26caff else 0) else (if j < 209 then (if j = 208 then 0x803ff53ed9aadf5751655f5f34a2947470c else 0) else (if j = 209 then 0x803ff4aea6d596c8bd3f699fd45aa06a700 else 0))) else (if j < 211 then (if j = 210 then 0x803ff52adcbe5ac7c544612034669271b0e else 0) else (if j < 212 then (if j = 211 then 0x803ff4ea7ac35b698d2a66e034327271f22 else 0) else (if j = 212 then 0x803ff5bed9aa5f082d165c9ff47e777572c else 0)))) else (if j < 264 then (if j < 214 then (if j = 213 then 0x803ff56ac2d11529010f636174267f6fb18 else 0) else (if j < 251 then (if j = 214 then 0x803ff682a9b4d8a8c92960e114867a6e31d else 0) else (if j = 251 then 0x803ffc95b27b179672263b6688c169c65f3 else 0))) else (if j < 275 then (if j < 270 then (if j = 264 then 0x803b9ffcf8739ab3f28d43a7d8c98ab45dc else 0) else (if j = 270 then 0x80358ffd95725d863141d2e228357e5799a else 0)) else (if j < 277 then (if j = 275 then 0x803245ee3370401e76e58ba194d54ca0ebd else 0) else (if j = 277 then 0x8033778e3d66801dcec38a62d4d93f9f6c2 else 0))))) else (if j < 359 then (if j < 355 then (if j < 337 then (if j = 309 then 0x8035e676475b801e430c9062646d17a3ee6 else 0) else (if j < 353 then (if j = 337 then 0x800014d9e5a723d7ae25556107d5acd25ad else 0) else (if j = 353 then 0x800cc46e5592667f68016360381a04b01a8 else 0))) else (if j < 357 then (if j < 356 then (if j = 355 then 0x800b24de4494ab0dfc016221186604af992 else 0) else (if j = 356 then 0x8007952244952a4de0015ea0f84e09b3d92 else 0)) else (if j < 358 then (if j = 357 then 0x800014be4d9babed1c11592338ba00b9d5b else 0) else (if j = 358 then 0x800564126590ab6e70015ea20855fdb8579 else 0)))) else (if j < 374 then (if j < 372 then (if j = 359 then 0x8003741e3c972d3e2c0159e0684e10bf97c else 0) else (if j < 373 then (if j = 372 then 0x8000152a2c98eb9c804d5921286e15ba979 else 0) else (if j = 373 then 0x800015821a9d299b28af5ae1f8ba0fb516a else 0))) else (if j < 420 then (if j < 397 then (if j = 374 then 0x8000142a5593ebfd28475b22787a08bb563 else 0) else (if j = 397 then 0x80001432bf1c2c8a8a5e3469b3ee7fa9e68 else 0)) else (if j < 439 then (if j = 420 then 0x80001aba36b2d58485df7ea53a126f7a0c5 else 0) else (if j = 439 then 0x803c35acf5a697c653f44855670ea945fff else 0)))))) else (if j < 725 then (if j < 627 then (if j < 619 then (if j < 442 then (if j = 441 then 0x800014f629996c9cd4375821787e0cbe16e else 0) else (if j < 510 then (if j = 442 then 0x80001506379e673b50c95be348cdffb5957 else 0) else (if j = 510 then 0x803ff67d4c8ba8982a4b49e1ea16cc31e98 else 0))) else (if j < 621 then (if j = 619 then 0x800019728565e167ad938ce717ed9c93d68 else 0) else (if j < 624 then (if j = 621 then 0x800019d2637c5f67d1578ea528399490587 else 0) else (if j = 624 then 0x800018f273745cf8a58f8b25681d9a95d7d else 0)))) else (if j < 710 then (if j < 651 then (if j = 627 then 0x80001946488adac8fd548ce3686d949219d else 0) else (if j < 652 then (if j = 651 then 0x8000177158955c25ff346d9898fe5c55acc else 0) else (if j = 652 then 0x80001709528f19960395689768be6b53afe else 0))) else (if j < 719 then (if j < 714 then (if j = 710 then 0x803ff8a8e49d1d59ae426e1d08120fe6cce else 0) else (if j = 714 then 0x80349c6c019473155a0d4a5ed98b5b7c133 else 0)) else (if j < 723 then (if j = 719 then 0x8038782401d9ef55663c4ddfdaa76e708f4 else 0) else (if j = 723 then 0x80314b2401ad6df5da2c576009830f77950 else 0))))) else (if j < 754 then (if j < 731 then (if j < 727 then (if j = 725 then 0x8039669d9a7bbb06a171419a5807ff77d6b else 0) else (if j < 730 then (if j = 727 then 0x8039883dce55bad69574409a5863ff7555f else 0) else (if j = 730 then 0x80394a99e9343d2589683dd9e89bff77559 else 0))) else (if j < 739 then (if j < 734 then (if j = 731 then 0x80394a6a1618bc66c5723e1aa8c3ff71157 else 0) else (if j = 734 then 0x8038f5d5fa69fa37456f42da883fff70d70 else 0)) else (if j < 740 then (if j = 739 then 0x803936f20a5ffa8759373edaa857ff71176 else 0) else (if j = 740 then 0x8038e6b6574cfa475548411a6887ff6b57b else 0)))) else (if j < 765 then (if j < 763 then (if j = 754 then 0x80001959afa29b182db298dbd9f9cb7a99f else 0) else (if j < 764 then (if j = 763 then 0x803ffae3c507e3c82921aad7e815688166a else 0) else (if j = 764 then 0x8034fbaf6d006218018899591841b97f645 else 0))) else (if j < 773 then (if j < 772 then (if j = 765 then 0x80301c17490064976590939af82dc480231 else 0) else (if j = 772 then 0x803fd98ba5006299597bb3d8e7f5717ca4b else 0)) else (if j < 777 then (if j = 773 then 0x803ff8474735ddaa815ab858d761747ce62 else 0) else (if j = 777 then 0x803ffb17b00ea2b8c0fab5d687cd6a81e66 else 0)))))))

private theorem pass000 :
    segment (fun k => checkPair 199 oHint uHint (199+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 199 oHint uHint (199+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 199 oHint uHint (199+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 199 oHint uHint (199+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 199 oHint uHint (199+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 199 oHint uHint (199+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 199 oHint uHint (199+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 199 oHint uHint (199+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 199 oHint uHint (199+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 199 oHint uHint (199+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 199 oHint uHint (199+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 199 oHint uHint (199+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 199 oHint uHint (199+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 199 oHint uHint (199+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 199 oHint uHint (199+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 199 oHint uHint (199+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 199 oHint uHint (199+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 199 oHint uHint (199+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 199 oHint uHint (199+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 199 oHint uHint (199+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 199 oHint uHint (199+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 199 oHint uHint (199+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 199 oHint uHint (199+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 199 oHint uHint (199+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 199 oHint uHint (199+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 199 oHint uHint (199+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 199 oHint uHint (199+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 199 oHint uHint (199+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 199 oHint uHint (199+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 199 oHint uHint (199+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 199 oHint uHint (199+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 199 oHint uHint (199+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 199 oHint uHint (199+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 199 oHint uHint (199+k)) 528 16 := by
  decide +kernel


private theorem pass544 :
    segment (fun k => checkPair 199 oHint uHint (199+k)) 544 16 := by
  decide +kernel


private theorem pass560 :
    segment (fun k => checkPair 199 oHint uHint (199+k)) 560 16 := by
  decide +kernel


private theorem pass576 :
    segment (fun k => checkPair 199 oHint uHint (199+k)) 576 8 := by
  decide +kernel


theorem checked : Rows 199 200 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 pass048)) (append_segment (append_segment pass064 pass080) (append_segment pass096 (append_segment pass112 pass128)))) (append_segment (append_segment (append_segment pass144 pass160) (append_segment pass176 pass192)) (append_segment (append_segment pass208 pass224) (append_segment pass240 (append_segment pass256 pass272))))) (append_segment (append_segment (append_segment (append_segment pass288 pass304) (append_segment pass320 pass336)) (append_segment (append_segment pass352 pass368) (append_segment pass384 (append_segment pass400 pass416)))) (append_segment (append_segment (append_segment pass432 pass448) (append_segment pass464 (append_segment pass480 pass496))) (append_segment (append_segment pass512 pass528) (append_segment pass544 (append_segment pass560 pass576))))))

end Row199

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
