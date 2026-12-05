import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row437

private def oHint (j : Nat) : Nat := (if j < 682 then (if j < 676 then (if j = 674 then 0x9f3415bde5ae577397938e113ffcd92ff0d else 0) else (if j < 677 then (if j = 676 then 0x9ef47535ddb25554639789527ffce42532d else 0) else (if j = 677 then 0xa1b40519edb45723ef87894f7ffcd731b37 else 0))) else (if j < 683 then (if j = 682 then 0x9c3244c1cabe97a4876a80d14ffcee33f1f else 0) else (if j < 687 then (if j = 683 then 0x9cf3548dddc416b44b6c7f8feffcf335330 else 0) else (if j = 687 then 0x9a720441bdcbd754d35477509ffd0635f33 else 0))))

private def uHint (j : Nat) : Nat := (if j < 619 then (if j < 499 then (if j < 489 then (if j < 487 then (if j < 467 then (if j = 466 then 0x8000195dec57adb356a08c56fc15395de9a else 0) else (if j = 467 then 0x8000196dbd586cf452958ed78bf1305f295 else 0)) else (if j < 488 then (if j = 487 then 0x800019257691235769f0639ee8623c8960f else 0) else (if j = 488 then 0x80001999d67ae1973df26f1f27ee2b8ba02 else 0))) else (if j < 493 then (if j < 491 then (if j = 489 then 0x80001a45757a63b7e9de691eb8721d8ba0e else 0) else (if j = 491 then 0x800019b5677be7a7a5db675d08ca2f89a11 else 0)) else (if j < 494 then (if j = 493 then 0x80001979bb6a626812146e1db82a168ea15 else 0) else (if j < 495 then (if j = 494 then 0x800019393a8127575e26635cc8d22e88e25 else 0) else (if j = 495 then 0x800018356f8726e76e1e631c98a64089a1d else 0))))) else (if j < 577 then (if j < 537 then (if j < 520 then (if j = 499 then 0x8000188d3a7f65e86e2d611c68ce238d22f else 0) else (if j = 520 then 0x80001502cc56a0f97e335022182dce8da8d else 0)) else (if j < 575 then (if j = 537 then 0x80001b26149b102436a98d21cb40d2566b3 else 0) else (if j < 576 then (if j = 575 then 0x803ff585bc71cfabeb284870a86e34a40fa else 0) else (if j = 576 then 0x803ff585bf7dcf3bb7084aaf08ae479a909 else 0)))) else (if j < 603 then (if j < 601 then (if j = 577 then 0x803ff62d926d8a0cdf52472e88ca42a1503 else 0) else (if j = 601 then 0x8000183a1c52e3f75a764ee227ca078728b else 0)) else (if j < 605 then (if j = 603 then 0x800017be1b4de3a7be974de197ddf587ea1 else 0) else (if j < 618 then (if j = 605 then 0x8000181e1e59e5c6867651227786118528d else 0) else (if j = 618 then 0x803ffc184a8d5fecd5478bf4367ad333d58 else 0)))))) else (if j < 629 then (if j < 623 then (if j < 621 then (if j < 620 then (if j = 619 then 0x8035289635db9366957479d56ffcf568225 else 0) else (if j = 620 then 0x8035e7fa36e30ff775787a552ffcfc68224 else 0)) else (if j < 622 then (if j = 621 then 0x8035d87a28df13773d4b7a94effcf867a2c else 0) else (if j = 622 then 0x8034c7a1eedfd4d8854c7c54fffcfe65a27 else 0))) else (if j < 625 then (if j < 624 then (if j = 623 then 0x8034c825ffd915b70d897c557ffcf168e1c else 0) else (if j = 624 then 0x8034d7ba06e34f98c16678959ffd0b64224 else 0)) else (if j < 626 then (if j = 625 then 0x8034b745c8df132901857c958ffd0266617 else 0) else (if j < 627 then (if j = 626 then 0x803607e5f6e0d188616f7b151ffcfe67a23 else 0) else (if j = 627 then 0x803597a9f2e74fb9753c79552ffd0d63a2b else 0))))) else (if j < 668 then (if j < 647 then (if j < 632 then (if j = 629 then 0x8034a729bfe5516a01557a957ffd1162622 else 0) else (if j = 632 then 0x8036f7898dea905a3d5c7d158ffd1163614 else 0)) else (if j < 658 then (if j = 647 then 0x803ff591797d0dec932c4a6d69364797110 else 0) else (if j < 667 then (if j = 658 then 0x803ff5791f81c63d2bca50ae579a949b0f0 else 0) else (if j = 667 then 0x800019a9887b97b9de2ea89529ad0b94e41 else 0)))) else (if j < 762 then (if j < 670 then (if j = 668 then 0x800018ad74831a7a920ba3d3e9e9059a647 else 0) else (if j = 670 then 0x800019e16791d5c7ee83b19738a1309162c else 0)) else (if j < 767 then (if j = 762 then 0x803ff3eec2962116fe1e942e84c1528c61a else 0) else (if j < 779 then (if j = 767 then 0x8037e7cbac721978d8cd787ff65dc261d42 else 0) else (if j = 779 then 0x8037a743c875153a10bc77bff621da5e949 else 0)))))))

private theorem pass000 :
    segment (fun k => checkPair 437 oHint uHint (437+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 437 oHint uHint (437+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 437 oHint uHint (437+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 437 oHint uHint (437+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 437 oHint uHint (437+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 437 oHint uHint (437+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 437 oHint uHint (437+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 437 oHint uHint (437+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 437 oHint uHint (437+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 437 oHint uHint (437+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 437 oHint uHint (437+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 437 oHint uHint (437+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 437 oHint uHint (437+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 437 oHint uHint (437+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 437 oHint uHint (437+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 437 oHint uHint (437+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 437 oHint uHint (437+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 437 oHint uHint (437+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 437 oHint uHint (437+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 437 oHint uHint (437+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 437 oHint uHint (437+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 437 oHint uHint (437+k)) 336 10 := by
  decide +kernel


theorem checked : Rows 437 438 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 (append_segment pass048 pass064))) (append_segment (append_segment pass080 (append_segment pass096 pass112)) (append_segment pass128 (append_segment pass144 pass160)))) (append_segment (append_segment (append_segment pass176 pass192) (append_segment pass208 (append_segment pass224 pass240))) (append_segment (append_segment pass256 (append_segment pass272 pass288)) (append_segment pass304 (append_segment pass320 pass336)))))

end Row437

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
