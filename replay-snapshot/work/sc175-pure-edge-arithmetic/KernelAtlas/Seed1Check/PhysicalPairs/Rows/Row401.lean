import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row401

private def oHint (_ : Nat) : Nat := 0

private def uHint (j : Nat) : Nat := (if j < 593 then (if j < 533 then (if j < 457 then (if j < 445 then (if j < 444 then (if j = 443 then 0x80001979bd71e347621587a714a68e8ad92 else 0) else (if j = 444 then 0x8000199dbd83a027a5e982e8f47e948b18b else 0)) else (if j < 446 then (if j = 445 then 0x800019fddc775e87022389e91436858a58f else 0) else (if j < 447 then (if j = 446 then 0x800019417a7e61f8261b7e2784ca8c8cda1 else 0) else (if j = 447 then 0x800019cdeb6fdfb7e1f48ae85442828e58a else 0)))) else (if j < 505 then (if j < 503 then (if j = 457 then 0x800018cdd7835f17123782e8743e998b99b else 0) else (if j < 504 then (if j = 503 then 0x8000193d716925f7fa4382e574fa858c9aa else 0) else (if j = 504 then 0x80001981b26861985a238626d48a7b901a0 else 0))) else (if j < 506 then (if j = 505 then 0x8000181d897ca467e2457ce5c4da9b8d1ad else 0) else (if j < 532 then (if j = 506 then 0x800018b9db722296be5887666472928b1a5 else 0) else (if j = 532 then 0x8000164e4a5ea43846545e26c5ca378fa38 else 0))))) else (if j < 545 then (if j < 540 then (if j < 537 then (if j = 533 then 0x800014e67e5d2199ae515ee5f64e0595239 else 0) else (if j = 537 then 0x80001a298d6a5ea77a7972621759ff8fe09 else 0)) else (if j < 541 then (if j = 540 then 0x8000194daa762246d6547520875e008fa14 else 0) else (if j < 543 then (if j = 541 then 0x80001915346d2437f2967522169a1593607 else 0) else (if j = 543 then 0x800016ca2d512408827c59e685ee398fe41 else 0)))) else (if j < 557 then (if j < 548 then (if j = 545 then 0x80001735f65ce6178e835d265596508d244 else 0) else (if j < 552 then (if j = 548 then 0x80001859ef5c2426b6985ca6c55a5a8b24d else 0) else (if j = 552 then 0x80001832114f22579e985826f5b64e8d647 else 0))) else (if j < 575 then (if j = 557 then 0x80001809dc61a1c7e2886ae286b61690e2c else 0) else (if j < 576 then (if j = 575 then 0x800018863b7795373ea1a368f5ed94755fd else 0) else (if j = 576 then 0x800018324a7d9517e269a0a896159b72608 else 0)))))) else (if j < 645 then (if j < 637 then (if j < 631 then (if j < 630 then (if j = 593 then 0x803995eda5a9001f1273606bc5b2d997d17 else 0) else (if j = 630 then 0x803ff95098795fcac27c89775572843b996 else 0)) else (if j < 632 then (if j = 631 then 0x803ff9ccb26c9fbbd63582b6866260371ba else 0) else (if j < 636 then (if j = 632 then 0x803ff7bc837edf2d3a418ef6d506b338588 else 0) else (if j = 636 then 0x80001945957e9b69d1faafa086559a951b9 else 0)))) else (if j < 640 then (if j < 638 then (if j = 637 then 0x800019ad618f558a3a17b55fe6598a959b8 else 0) else (if j < 639 then (if j = 638 then 0x80001981d46b607a9d77ad9f7691af951af else 0) else (if j = 639 then 0x80001915b56822baa195a9df66a9a4975ba else 0))) else (if j < 641 then (if j = 640 then 0x80001a19707d975b85c6b55e96718d995b6 else 0) else (if j < 642 then (if j = 641 then 0x800019193c88193aae23afdf5671819adc3 else 0) else (if j = 642 then 0x800019b541899329ee85b6a0b5f18096dc3 else 0))))) else (if j < 710 then (if j < 707 then (if j < 658 then (if j = 645 then 0x80001a1d9975d7fa2209b49fd65993931be else 0) else (if j = 658 then 0x8000165de3770cdc12d2a1e3f6956d72655 else 0)) else (if j < 708 then (if j = 707 then 0x800018a57f91d659565ab0a0f61d92961bd else 0) else (if j < 709 then (if j = 708 then 0x8000196132a2093a02e1badf360d7096dd2 else 0) else (if j = 709 then 0x80001869269a91f9cec6b2e046017a9a9cb else 0)))) else (if j < 751 then (if j < 748 then (if j = 710 then 0x800019195b940ec8a6fab59ce7114a92204 else 0) else (if j < 750 then (if j = 748 then 0x80035ffd563d62a719c48b2fa32a5f96d4c else 0) else (if j = 750 then 0x80066ffdb71c630769cc8aef53865493d50 else 0))) else (if j < 761 then (if j = 751 then 0x8002bffa56006437698d89b1e3166593d3a else 0) else (if j < 762 then (if j = 761 then 0x8035e747a47796a9f8c987fff3f21364d47 else 0) else (if j = 762 then 0x8036769fb86ad3fad90689bff40a0c61152 else 0)))))))

private theorem pass000 :
    segment (fun k => checkPair 401 oHint uHint (401+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 401 oHint uHint (401+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 401 oHint uHint (401+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 401 oHint uHint (401+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 401 oHint uHint (401+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 401 oHint uHint (401+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 401 oHint uHint (401+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 401 oHint uHint (401+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 401 oHint uHint (401+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 401 oHint uHint (401+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 401 oHint uHint (401+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 401 oHint uHint (401+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 401 oHint uHint (401+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 401 oHint uHint (401+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 401 oHint uHint (401+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 401 oHint uHint (401+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 401 oHint uHint (401+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 401 oHint uHint (401+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 401 oHint uHint (401+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 401 oHint uHint (401+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 401 oHint uHint (401+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 401 oHint uHint (401+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 401 oHint uHint (401+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 401 oHint uHint (401+k)) 368 14 := by
  decide +kernel


theorem checked : Rows 401 402 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment pass048 (append_segment pass064 pass080))) (append_segment (append_segment pass096 (append_segment pass112 pass128)) (append_segment pass144 (append_segment pass160 pass176)))) (append_segment (append_segment (append_segment pass192 (append_segment pass208 pass224)) (append_segment pass240 (append_segment pass256 pass272))) (append_segment (append_segment pass288 (append_segment pass304 pass320)) (append_segment pass336 (append_segment pass352 pass368)))))

end Row401

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
