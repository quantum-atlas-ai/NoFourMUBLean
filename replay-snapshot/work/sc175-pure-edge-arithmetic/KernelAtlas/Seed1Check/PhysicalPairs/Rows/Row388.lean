import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row388

private def oHint (j : Nat) : Nat := (if j < 613 then (if j < 610 then (if j < 609 then (if j = 608 then 0x6a712a2cad52e3dffd4bd25d67fcd0b9929 else 0) else (if j = 609 then 0x676f9a40915c623ffd56d29d97b0feb0930 else 0)) else (if j < 611 then (if j = 610 then 0x69f1ca80cd58214ffd29d75ba81cc5c1115 else 0) else (if j < 612 then (if j = 611 then 0x6770fa64bb5ba10ffd39d71b87dcecbb919 else 0) else (if j = 612 then 0x65721af09c58a2cffd25d61ba7b4dbc4d0e else 0)))) else (if j < 616 then (if j < 614 then (if j = 613 then 0x65b2db90c95d9faffcebdb9b67b4b7ca10b else 0) else (if j < 615 then (if j = 614 then 0x62f1cb4ccd659dfffcf3de1a478ce2c410b else 0) else (if j = 615 then 0x64f10ac0e465de0ffcfddddb07c4e2ba91a else 0))) else (if j < 617 then (if j = 616 then 0x6570caa0b85f21bffd13d81d178ce2b5932 else 0) else (if j < 618 then (if j = 617 then 0x65b0aa48b55ba0fffd47db5d17f0e0b191f else 0) else (if j = 618 then 0x56f5ac98bf71170ffcedf55bd74096cc4d3 else 0)))))

private def uHint (j : Nat) : Nat := (if j < 414 then (if j < 408 then (if j < 405 then (if j < 404 then (if j = 403 then 0x80001746808ea8c5c1726aa1f8826098d5a else 0) else (if j = 404 then 0x800017fac09028955d1466a28872669cd50 else 0)) else (if j < 406 then (if j = 405 then 0x800017c69098a4d5756c6ae218aa5c9a94a else 0) else (if j < 407 then (if j = 406 then 0x800018d2bda0e4b46d1f6aa1e8b26c9bd38 else 0) else (if j = 407 then 0x800017fe7aa126e4b1646d6128ca7396143 else 0)))) else (if j < 410 then (if j < 409 then (if j = 408 then 0x800017c248a2e474e1c071e0f8da6a93942 else 0) else (if j = 409 then 0x800018666790a4c5f1716e6188965f96d55 else 0)) else (if j < 411 then (if j = 410 then 0x800018feae926475a51169a2789a5d9a54f else 0) else (if j < 413 then (if j = 411 then 0x800019025fa2a10509847220f8d66595d3d else 0) else (if j = 413 then 0x8000189a45b19fe461be736079226a94130 else 0))))) else (if j < 672 then (if j < 436 then (if j < 415 then (if j = 414 then 0x800017de439c24a5f58e6e2178ea5992d57 else 0) else (if j = 415 then 0x8000189a799fa585752868e3091a5191956 else 0)) else (if j < 438 then (if j = 436 then 0x800018e17cc994d45ab197dc54dad453a74 else 0) else (if j < 439 then (if j = 438 then 0x800019552cd053b51aab99dbf51ad55066e else 0) else (if j = 439 then 0x800018955ec196852eb4959cc506ce52a78 else 0)))) else (if j < 743 then (if j < 710 then (if j = 672 then 0x803ff5b220b9d3299dffb9db64cf0a89900 else 0) else (if j = 710 then 0x803ff5fad6ad4745bf188b6df316cb699b8 else 0)) else (if j < 745 then (if j = 743 then 0x800019b5919b986812079b5ba939b09b169 else 0) else (if j < 758 then (if j = 745 then 0x8009bffc057121a5d6ad9798a5e6478163e else 0) else (if j = 758 then 0x80001999719717b7c261981b1985b19e160 else 0))))))

private theorem pass000 :
    segment (fun k => checkPair 388 oHint uHint (388+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 388 oHint uHint (388+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 388 oHint uHint (388+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 388 oHint uHint (388+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 388 oHint uHint (388+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 388 oHint uHint (388+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 388 oHint uHint (388+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 388 oHint uHint (388+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 388 oHint uHint (388+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 388 oHint uHint (388+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 388 oHint uHint (388+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 388 oHint uHint (388+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 388 oHint uHint (388+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 388 oHint uHint (388+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 388 oHint uHint (388+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 388 oHint uHint (388+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 388 oHint uHint (388+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 388 oHint uHint (388+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 388 oHint uHint (388+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 388 oHint uHint (388+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 388 oHint uHint (388+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 388 oHint uHint (388+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 388 oHint uHint (388+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 388 oHint uHint (388+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 388 oHint uHint (388+k)) 384 11 := by
  decide +kernel


theorem checked : Rows 388 389 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment pass048 (append_segment pass064 pass080))) (append_segment (append_segment pass096 (append_segment pass112 pass128)) (append_segment pass144 (append_segment pass160 pass176)))) (append_segment (append_segment (append_segment pass192 (append_segment pass208 pass224)) (append_segment pass240 (append_segment pass256 pass272))) (append_segment (append_segment pass288 (append_segment pass304 pass320)) (append_segment (append_segment pass336 pass352) (append_segment pass368 pass384)))))

end Row388

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
