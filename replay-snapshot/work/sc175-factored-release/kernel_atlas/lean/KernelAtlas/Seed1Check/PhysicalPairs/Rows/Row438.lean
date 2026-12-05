import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row438

private def oHint (j : Nat) : Nat := (if j < 681 then (if j < 676 then (if j < 674 then (if j < 673 then (if j = 672 then 0xa634a66df2981603efb296d35ffcea19f0e else 0) else (if j = 673 then 0xa632c64a0a9a5953878292d03ffce62d307 else 0)) else (if j < 675 then (if j = 674 then 0xa334a63605a196d3939391925ffcf524afd else 0) else (if j = 675 then 0xa23285d5efa517f41f7e8d127ffcf628afd else 0))) else (if j < 679 then (if j < 677 then (if j = 676 then 0xa335259202a554446f9d8d13dffd0018b1d else 0) else (if j = 677 then 0xa574a59216a49683fb868e10affcf425724 else 0)) else (if j < 680 then (if j = 679 then 0xa4b25521fda9d7e47b7189909ffcf829b22 else 0) else (if j = 680 then 0xa572c4e1e6b8d7845f67858dfffcfd2fb42 else 0)))) else (if j < 686 then (if j < 683 then (if j < 682 then (if j = 681 then 0xa1f214b200b818444759844f6ffd0334b16 else 0) else (if j = 682 then 0x9ff294f5f7b316d4976883927ffd0c28f0e else 0)) else (if j < 685 then (if j = 683 then 0xa0f404be0eb6d5e4676a83115ffd0f2931d else 0) else (if j = 685 then 0xa2b22419f2bf56e4ef597fd01ffd102b735 else 0))) else (if j < 715 then (if j < 687 then (if j = 686 then 0x9ef063b5dccc9894e73e78cefffd203ab18 else 0) else (if j = 687 then 0x9e32643df1c15654f75179d1effd232ab21 else 0)) else (if j < 717 then (if j = 715 then 0xa3308309badf57a5233a74cc3ffd2c37b55 else 0) else (if j = 717 then 0xa22dd2b56eed99e55335724a6ffd344633d else 0)))))

private def uHint (j : Nat) : Nat := (if j < 618 then (if j < 488 then (if j < 469 then (if j < 467 then (if j < 466 then (if j = 452 then 0x803d6f75575a2b656155ffd5162d867b5ba else 0) else (if j = 466 then 0x80001975ef54aea2e2af95111d5d414d2ba else 0)) else (if j < 468 then (if j = 467 then 0x80001981c2556db3e6a39711ed29374eeb6 else 0) else (if j = 468 then 0x800019b5b2642c441a7796d1bd213754ea5 else 0))) else (if j < 473 then (if j < 470 then (if j = 469 then 0x80001975df656914527c97120ced45546a2 else 0) else (if j = 470 then 0x8000189a1251aa944eb993d28cf5524c2b8 else 0)) else (if j < 476 then (if j = 473 then 0x80001895e456ac649ea392929d01484eeb6 else 0) else (if j < 487 then (if j = 476 then 0x80001891e168a8647ea89492ecad4f53aa6 else 0) else (if j = 487 then 0x800018f9748ce4a761f96b5a29123884227 else 0))))) else (if j < 495 then (if j < 491 then (if j < 489 then (if j = 488 then 0x80001971d176a2f739fc75da589e2886e1b else 0) else (if j = 489 then 0x80001a1575766517d5e77059d9261c86627 else 0)) else (if j < 493 then (if j = 491 then 0x800019916577a8d791e66e9839763084228 else 0) else (if j < 494 then (if j = 493 then 0x8000194db966e3c7fe1c7518e8da1689e2d else 0) else (if j = 494 then 0x800019113b7ce8b74e2d6ad8197e2f8363b else 0)))) else (if j < 537 then (if j < 499 then (if j = 495 then 0x800018196d82a81766276a97e9523f84634 else 0) else (if j = 499 then 0x800018613d7ba728563468d7b97a2387a43 else 0)) else (if j < 577 then (if j = 537 then 0x80001b861a98ce442ab59b1c2bf4d54cacc else 0) else (if j < 603 then (if j = 577 then 0x803ff5b1ab67c93dbf434f2b190a20a451e else 0) else (if j = 603 then 0x800017d20a5123c7ae99589ea841f582e9f else 0)))))) else (if j < 628 then (if j < 623 then (if j < 620 then (if j < 619 then (if j = 618 then 0x803ffbd86b89defd293f9430e6e6c32dd79 else 0) else (if j = 619 then 0x8033b85a30d614e6e17281921ffd2e5e22b else 0)) else (if j < 621 then (if j = 620 then 0x803497d632dc11d7a5778191effd335e22a else 0) else (if j < 622 then (if j = 621 then 0x8034784626d8d4f7754e81d1bffd305da31 else 0) else (if j = 622 then 0x8033977df1d9d618995082d1fffd355be2b else 0)))) else (if j < 625 then (if j < 624 then (if j = 623 then 0x803367f200d3d6e7558583523ffd2a5ee22 else 0) else (if j = 624 then 0x8033b79a06dcd168c9677fd29ffd405a629 else 0)) else (if j < 626 then (if j = 625 then 0x8033872dced914990d8383128ffd385ca1d else 0) else (if j < 627 then (if j = 626 then 0x8034b7c1f8da13287d6f8211fffd355de28 else 0) else (if j = 627 then 0x8034778df5e05179694280123ffd425a22f else 0))))) else (if j < 658 then (if j < 630 then (if j < 629 then (if j = 628 then 0x8033b7e1c2d617085d7682d2cffd335ca1d else 0) else (if j = 629 then 0x8033a719c6df12f9e55a80d2bffd4559225 else 0)) else (if j < 632 then (if j = 630 then 0x803668a1a8e21597b57380144ffd315e20d else 0) else (if j < 647 then (if j = 632 then 0x8036876598e7119a395680143ffd405ae10 else 0) else (if j = 647 then 0x803ff50d90778c9d7f23526a595a2a9952a else 0)))) else (if j < 668 then (if j < 667 then (if j = 658 then 0x803ff50d2c7dc50ddbd04ff0171e76a3cf2 else 0) else (if j = 667 then 0x800019e1767e56ea361eb04c9ae5079126d else 0)) else (if j < 670 then (if j = 668 then 0x800019056485999ad9f8aacb7b250296e72 else 0) else (if j < 762 then (if j = 670 then 0x80001a194b9414888a76b15309492593e46 else 0) else (if j = 762 then 0x803ff3caaa986197062ba1e765794188648 else 0)))))))

private theorem pass000 :
    segment (fun k => checkPair 438 oHint uHint (438+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 438 oHint uHint (438+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 438 oHint uHint (438+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 438 oHint uHint (438+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 438 oHint uHint (438+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 438 oHint uHint (438+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 438 oHint uHint (438+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 438 oHint uHint (438+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 438 oHint uHint (438+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 438 oHint uHint (438+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 438 oHint uHint (438+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 438 oHint uHint (438+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 438 oHint uHint (438+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 438 oHint uHint (438+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 438 oHint uHint (438+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 438 oHint uHint (438+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 438 oHint uHint (438+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 438 oHint uHint (438+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 438 oHint uHint (438+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 438 oHint uHint (438+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 438 oHint uHint (438+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 438 oHint uHint (438+k)) 336 9 := by
  decide +kernel


theorem checked : Rows 438 439 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 (append_segment pass048 pass064))) (append_segment (append_segment pass080 (append_segment pass096 pass112)) (append_segment pass128 (append_segment pass144 pass160)))) (append_segment (append_segment (append_segment pass176 pass192) (append_segment pass208 (append_segment pass224 pass240))) (append_segment (append_segment pass256 (append_segment pass272 pass288)) (append_segment pass304 (append_segment pass320 pass336)))))

end Row438

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
