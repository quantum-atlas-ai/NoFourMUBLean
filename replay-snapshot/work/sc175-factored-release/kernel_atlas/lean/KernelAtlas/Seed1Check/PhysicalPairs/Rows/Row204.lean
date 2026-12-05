import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row204

private def oHint (j : Nat) : Nat := (if j < 767 then (if j < 519 then (if j < 514 then (if j = 513 then 0xbe5708db3b301a36fe765429e2c21bffd5b else 0) else (if j < 515 then (if j = 514 then 0xbe96b88b56331756d29c55a9024e28ffd73 else 0) else (if j = 515 then 0xbf1889274828de65f27354e9b2be21ffd58 else 0))) else (if j < 598 then (if j = 519 then 0xbd9768ab65279bc6aa7753a7c27239ffd79 else 0) else (if j < 766 then (if j = 598 then 0xbf1828c3492899473a8c5667a2c22cffd66 else 0) else (if j = 766 then 0x718aa6f7ff2e0c8bade5d55cc24cb2777ed else 0)))) else (if j < 780 then (if j < 778 then (if j = 767 then 0x7d07f773ff26ce8cd579e6dcc20071843cb else 0) else (if j < 779 then (if j = 778 then 0x73c8c73fff338b5b81dadedd523c9f70fef else 0) else (if j = 779 then 0x82497707ff2ccc8cb5a5e1dc21cc95897bd else 0))) else (if j < 781 then (if j = 780 then 0x8485c763ff318b3c8d97f4dd11a46c7cfc6 else 0) else (if j < 782 then (if j = 781 then 0x7b0997a3ff354d3af5bfdc5b01f8b97e3e0 else 0) else (if j = 782 then 0x8c8717cbff324d6c057bf1da91648b8b3b2 else 0)))))

private def uHint (j : Nat) : Nat := (if j < 436 then (if j < 283 then (if j < 214 then (if j < 210 then (if j < 208 then (if j = 207 then 0x803ff48e87c35dd89d4f8418532e6774f75 else 0) else (if j < 209 then (if j = 208 then 0x803ff50ec0ae20d7b9537b58d34e5b7bf7b else 0) else (if j = 209 then 0x803ff4968fd898590d2984d962f26572f76 else 0))) else (if j < 212 then (if j < 211 then (if j = 210 then 0x803ff50ac4c15c38252f7c59f30a5a7937e else 0) else (if j = 211 then 0x803ff4ca64c61cf9d9198219a2ca3b7b393 else 0)) else (if j < 213 then (if j = 212 then 0x803ff592c1ad60588d067859b326407d398 else 0) else (if j = 213 then 0x803ff552acd416a954f97e1b32c2487838a else 0)))) else (if j < 275 then (if j < 270 then (if j < 264 then (if j = 214 then 0x803ff65293b85a5919147c9a93224475f91 else 0) else (if j = 264 then 0x803d8ffd20719b23768646a677d975be214 else 0)) else (if j < 274 then (if j = 270 then 0x80352ffdab705d96452cd35f57fd6c5a1df else 0) else (if j = 274 then 0x8036b6ae3c67001e16e1971da2e512ba72e else 0))) else (if j < 278 then (if j < 277 then (if j = 275 then 0x8032d59e3272401e9ae6931cc3c144aef08 else 0) else (if j = 277 then 0x8033d72e3d68c01dfac3915dc3c53aadf0e else 0)) else (if j < 280 then (if j = 278 then 0x803ba5ba3d55001efb2a9fdd21ecccc4b74 else 0) else (if j = 280 then 0x8034864a1d72401e42e3955d232d2bb1332 else 0))))) else (if j < 355 then (if j < 310 then (if j < 292 then (if j = 283 then 0x803e17d66e3dc01db71ba0de41d0a6c7388 else 0) else (if j < 309 then (if j = 292 then 0x803ff6366dc49c4994d2875b53ca556435d else 0) else (if j = 309 then 0x8036461a435f401e5312981cb34113b373a else 0))) else (if j < 337 then (if j < 311 then (if j = 310 then 0x803df72a6043c01e0f28a39d51a4a4c37a9 else 0) else (if j = 311 then 0x803dc8621067401ef26c9a9da25cecb6f75 else 0)) else (if j < 353 then (if j = 337 then 0x8000150ddba36217665e581d46b1bfdf5e9 else 0) else (if j = 353 then 0x800d94664d91262fb801655de75a01bd1c9 else 0)))) else (if j < 397 then (if j < 358 then (if j < 356 then (if j = 355 then 0x800bf4ee3a92ab8e1001641ed7aa01bb9b5 else 0) else (if j = 356 then 0x8009152639932a5e200161de778205c05b9 else 0)) else (if j < 359 then (if j = 358 then 0x80065416598e2bdea0015fdf477dfdc71a2 else 0) else (if j = 359 then 0x8005543a32942d9e48015d5db76a0dcc9a8 else 0))) else (if j < 433 then (if j < 431 then (if j = 397 then 0x8000144abd1e6d1a8648422793165fae29b else 0) else (if j = 431 then 0x8039a5cd0c969b46efbc6a9236ae604b7ff else 0)) else (if j < 435 then (if j = 433 then 0x8039c5cd32859b47a3af6b1147066b477ff else 0) else (if j = 435 then 0x8038c640c9909cc7abb56cd276b64f4d7ff else 0)))))) else (if j < 723 then (if j < 650 then (if j < 510 then (if j < 438 then (if j = 436 then 0x8039a60d1cabd6f5d7cc6592b67a6a4d3ff else 0) else (if j < 439 then (if j = 438 then 0x8038d648d0b0980643cc6813864e544ffff else 0) else (if j = 439 then 0x803a05d8f9a3d8d6e7bd6a1296a65d4a7ff else 0))) else (if j < 621 then (if j < 582 then (if j = 510 then 0x803ff571738fa817928b671be92e922971f else 0) else (if j = 582 then 0x8000180d5e89da85eb557f94382a4056b20 else 0)) else (if j < 627 then (if j = 621 then 0x800019fa4e83ddc80949996087c17590de9 else 0) else (if j = 627 then 0x800019723191d9893144979ee80976925f8 else 0)))) else (if j < 656 then (if j < 652 then (if j < 651 then (if j = 650 then 0x800017a9408e5de5eb437e1438524b5371d else 0) else (if j = 651 then 0x8000175d5093da75af767c13185e4a53f34 else 0)) else (if j < 653 then (if j = 652 then 0x800016f9478e17f5b7d4791188165651769 else 0) else (if j = 653 then 0x800017a9448fd1069fd87c52b8164f52b48 else 0))) else (if j < 714 then (if j < 710 then (if j = 656 then 0x80012731499a4c36efff7a92282e5653348 else 0) else (if j = 710 then 0x803ff884f4a11e796a2c701b771205f2cfd else 0)) else (if j < 719 then (if j = 714 then 0x80376c68018f370515f6519b38ef768094d else 0) else (if j = 719 then 0x803997b001dd71953a33559d8a7b7a6f500 else 0))))) else (if j < 770 then (if j < 764 then (if j < 756 then (if j < 754 then (if j = 723 then 0x80322aec01aeafc5ba225f1da9231279169 else 0) else (if j = 754 then 0x8000199db8a39a1831a7ac5588e18983a25 else 0)) else (if j < 763 then (if j = 756 then 0x800019d1ac8f9a37fa01ab5628c18c84e1e else 0) else (if j = 763 then 0x803ffa9bcc136298410fb611f6c9388f2f5 else 0))) else (if j < 768 then (if j < 765 then (if j = 764 then 0x8036eb9f920061681d6fa4d437558b896af else 0) else (if j = 765 then 0x80318c0f61006427717e9c1747719f88a83 else 0)) else (if j < 769 then (if j = 768 then 0x803ff82b4d4c60597d19bb53c6512f8daf5 else 0) else (if j = 769 then 0x803ff987562e5e59196cb69116d5598d2e8 else 0)))) else (if j < 774 then (if j < 772 then (if j < 771 then (if j = 770 then 0x803ff83f0e521bfa255bbc129641548baed else 0) else (if j = 771 then 0x803ff6b70f56a199e15dc1944611378f6d4 else 0)) else (if j < 773 then (if j = 772 then 0x803ff95bae0b21795d67be52e6a93f8a6da else 0) else (if j = 773 then 0x803ff83b4f3edcaa7147c093462d4989ee8 else 0))) else (if j < 776 then (if j < 775 then (if j = 774 then 0x803ff662fe65de9ac93dc31505e13c896e2 else 0) else (if j = 775 then 0x803ff8a7603b23d87137bc92e66935952d0 else 0)) else (if j < 777 then (if j = 776 then 0x803ff9e77326dd699944bc91768d5a8dadb else 0) else (if j = 777 then 0x803ffac3ae1b21a8c8eeba1256dd498d6d0 else 0)))))))

private theorem pass000 :
    segment (fun k => checkPair 204 oHint uHint (204+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 204 oHint uHint (204+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 204 oHint uHint (204+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 204 oHint uHint (204+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 204 oHint uHint (204+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 204 oHint uHint (204+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 204 oHint uHint (204+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 204 oHint uHint (204+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 204 oHint uHint (204+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 204 oHint uHint (204+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 204 oHint uHint (204+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 204 oHint uHint (204+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 204 oHint uHint (204+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 204 oHint uHint (204+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 204 oHint uHint (204+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 204 oHint uHint (204+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 204 oHint uHint (204+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 204 oHint uHint (204+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 204 oHint uHint (204+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 204 oHint uHint (204+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 204 oHint uHint (204+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 204 oHint uHint (204+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 204 oHint uHint (204+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 204 oHint uHint (204+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 204 oHint uHint (204+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 204 oHint uHint (204+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 204 oHint uHint (204+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 204 oHint uHint (204+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 204 oHint uHint (204+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 204 oHint uHint (204+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 204 oHint uHint (204+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 204 oHint uHint (204+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 204 oHint uHint (204+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 204 oHint uHint (204+k)) 528 16 := by
  decide +kernel


private theorem pass544 :
    segment (fun k => checkPair 204 oHint uHint (204+k)) 544 16 := by
  decide +kernel


private theorem pass560 :
    segment (fun k => checkPair 204 oHint uHint (204+k)) 560 16 := by
  decide +kernel


private theorem pass576 :
    segment (fun k => checkPair 204 oHint uHint (204+k)) 576 3 := by
  decide +kernel


theorem checked : Rows 204 205 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 pass048)) (append_segment (append_segment pass064 pass080) (append_segment pass096 (append_segment pass112 pass128)))) (append_segment (append_segment (append_segment pass144 pass160) (append_segment pass176 pass192)) (append_segment (append_segment pass208 pass224) (append_segment pass240 (append_segment pass256 pass272))))) (append_segment (append_segment (append_segment (append_segment pass288 pass304) (append_segment pass320 pass336)) (append_segment (append_segment pass352 pass368) (append_segment pass384 (append_segment pass400 pass416)))) (append_segment (append_segment (append_segment pass432 pass448) (append_segment pass464 (append_segment pass480 pass496))) (append_segment (append_segment pass512 pass528) (append_segment pass544 (append_segment pass560 pass576))))))

end Row204

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
