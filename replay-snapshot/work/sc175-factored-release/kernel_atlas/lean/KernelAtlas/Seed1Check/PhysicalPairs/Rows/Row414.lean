import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row414

private def oHint (j : Nat) : Nat := (if j < 663 then (if j < 659 then (if j < 454 then (if j < 453 then (if j = 442 then 0x2f12f223c369a17879dd1aac034bffa1d6f else 0) else (if j = 453 then 0x3591f37b9d5a68a60a1316ea844bff8f9a1 else 0)) else (if j < 455 then (if j = 454 then 0x2e0df2e3ff52a26791f602ec6377fba65b0 else 0) else (if j = 455 then 0x380e12bbff59228831bc0a69b3abe7acdac else 0))) else (if j < 661 then (if j < 660 then (if j = 659 then 0xf664ff25f80c574f44c1f888c75cb0ffd28 else 0) else (if j = 660 then 0xee257e762a005a4ee8d4f107d8189eee580 else 0)) else (if j < 662 then (if j = 661 then 0xfce63f19ec0516af50f4ffc677e077ff14e else 0) else (if j = 662 then 0xefa50e92001693ced509ffcb4700d8f2104 else 0)))) else (if j < 667 then (if j < 665 then (if j < 664 then (if j = 663 then 0xf8645fb1d217532ea502fb894764ecffcd3 else 0) else (if j = 664 then 0xf2a54e9a1306160f1105ffc9378ca6f153c else 0)) else (if j < 666 then (if j = 665 then 0xeea74e123614d6cf64a6ffc9a6f8beefd46 else 0) else (if j = 666 then 0xf4667f3e2011537f0ccaffc80760edf5cff else 0))) else (if j < 669 then (if j < 668 then (if j = 667 then 0xefe6fe82400795df08dcffc7b7bcc2e954e else 0) else (if j = 668 then 0xfba86f062e0898aff05fff8497949cffd59 else 0)) else (if j < 670 then (if j = 669 then 0xf826cf11dc18d38e811effc8b788c4fa102 else 0) else (if j < 671 then (if j = 670 then 0xe5a82dddc93c103cb59dffcdb708cee1d22 else 0) else (if j = 671 then 0xf6a73d7dbf24d9bdd938ffc5680095eed76 else 0))))))

private def uHint (j : Nat) : Nat := (if j < 473 then (if j < 448 then (if j < 437 then (if j < 433 then (if j < 431 then (if j = 428 then 0x800019ea6d56e3b8915e951f654240aa180 else 0) else (if j = 431 then 0x800019ea1660e3e90d6b915eb55256aad7b else 0)) else (if j < 436 then (if j = 433 then 0x80001a3e3e4822e9b579919eb55a3db157a else 0) else (if j = 436 then 0x80001a25dd7a5f388599925e959e55a3580 else 0))) else (if j < 439 then (if j < 438 then (if j = 437 then 0x80001a19ef719e398d7b8f9e857a54a8d83 else 0) else (if j = 438 then 0x80001ad9668a1d88fd9e915e25aa72a296d else 0)) else (if j < 444 then (if j = 439 then 0x80001a2dbe71df8909b3905e35c251a717d else 0) else (if j = 444 then 0x8000155e95b995c8e59f4f22967ee7929c5 else 0)))) else (if j < 468 then (if j < 457 then (if j < 456 then (if j = 448 then 0x8000149e7ec852a9d5a44ca26672f7939c2 else 0) else (if j = 456 then 0x800015aa90ba113901d14c22e69ee0925cc else 0)) else (if j < 466 then (if j = 457 then 0x800014e6b6ba53a841e24b6326bee68f5c6 else 0) else (if j = 466 then 0x8000174a5191649731847f62e9ce4062d96 else 0))) else (if j < 471 then (if j < 469 then (if j = 468 then 0x800017562398e538214d7fe2ea0a3d5f598 else 0) else (if j = 469 then 0x8000179e4598a1c7b56980a299e62e631a2 else 0)) else (if j < 472 then (if j = 471 then 0x800016727598227825627c24a9de3863987 else 0) else (if j = 472 then 0x8000171a2196a2993d4b7e23f9de3761595 else 0))))) else (if j < 529 then (if j < 523 then (if j < 475 then (if j < 474 then (if j = 473 then 0x800015e6398ee5a925747b64e9c65261579 else 0) else (if j = 474 then 0x8000168e51a06338f91f7ce48a16336058a else 0)) else (if j < 520 then (if j = 475 then 0x80001556659323f92d7679a589d64764171 else 0) else (if j = 520 then 0x8000e1c7ff9793cc28f0685189fd68a26ea else 0))) else (if j < 527 then (if j < 524 then (if j = 523 then 0x8000134b539058fb19446a1289e168a06e2 else 0) else (if j = 524 then 0x800012d37ca5da6a5cf96392fa39729eadf else 0)) else (if j < 528 then (if j = 527 then 0x80001456fb939a2a95586a12a9d572a22d2 else 0) else (if j = 528 then 0x800014eade8d5a9a35786c1369bd769e6ce else 0)))) else (if j < 766 then (if j < 568 then (if j < 530 then (if j = 529 then 0x8000147eef9c1ea9992b65148a097c9bacd else 0) else (if j = 530 then 0x800013e6cb9a1d29bd8c6a1459d9729dac9 else 0)) else (if j < 599 then (if j = 568 then 0x8035c67bff85d796553e6bb886be3d60d5a else 0) else (if j = 599 then 0x8000157ada9217ca456f6c1269c17ea0ec9 else 0))) else (if j < 781 then (if j < 767 then (if j = 766 then 0x800016ea4e809cba01ac8361176e6e77db7 else 0) else (if j = 767 then 0x800016fa2b8ae179ad6b86a0a7566f80194 else 0)) else (if j < 782 then (if j = 781 then 0x80001782228c9ed9518988205796647a5a3 else 0) else (if j = 782 then 0x80001755fb98a2890d628a5ff7a66380186 else 0))))))

private theorem pass000 :
    segment (fun k => checkPair 414 oHint uHint (414+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 414 oHint uHint (414+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 414 oHint uHint (414+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 414 oHint uHint (414+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 414 oHint uHint (414+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 414 oHint uHint (414+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 414 oHint uHint (414+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 414 oHint uHint (414+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 414 oHint uHint (414+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 414 oHint uHint (414+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 414 oHint uHint (414+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 414 oHint uHint (414+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 414 oHint uHint (414+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 414 oHint uHint (414+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 414 oHint uHint (414+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 414 oHint uHint (414+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 414 oHint uHint (414+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 414 oHint uHint (414+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 414 oHint uHint (414+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 414 oHint uHint (414+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 414 oHint uHint (414+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 414 oHint uHint (414+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 414 oHint uHint (414+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 414 oHint uHint (414+k)) 368 1 := by
  decide +kernel


theorem checked : Rows 414 415 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment pass048 (append_segment pass064 pass080))) (append_segment (append_segment pass096 (append_segment pass112 pass128)) (append_segment pass144 (append_segment pass160 pass176)))) (append_segment (append_segment (append_segment pass192 (append_segment pass208 pass224)) (append_segment pass240 (append_segment pass256 pass272))) (append_segment (append_segment pass288 (append_segment pass304 pass320)) (append_segment pass336 (append_segment pass352 pass368)))))

end Row414

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
