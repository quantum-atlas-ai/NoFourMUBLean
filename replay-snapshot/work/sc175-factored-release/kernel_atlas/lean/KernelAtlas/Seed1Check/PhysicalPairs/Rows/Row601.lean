import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row601

private def oHint (j : Nat) : Nat := (if j = 710 then 0xa0af0231e4adb183eac305585b03ff6a200 else 0)

private def uHint (j : Nat) : Nat := (if j < 652 then (if j < 616 then (if j < 612 then (if j < 610 then (if j < 609 then (if j = 608 then 0x803ff664c0877a37cdf9646fb9e11c9e164 else 0) else (if j = 609 then 0x803ff7e4457cfc693dc15a7119c121a455e else 0)) else (if j < 611 then (if j = 610 then 0x803ff6191a9ff376ddf5626eda2d35a1943 else 0) else (if j = 611 then 0x803ff700d68ab5685dd85befca0533a3950 else 0))) else (if j < 614 then (if j < 613 then (if j = 612 then 0x803ff688ec8eb2e81e0665b049a92f99964 else 0) else (if j = 613 then 0x803ff6a14aaeed4691dc6a2ee9c1409d148 else 0)) else (if j < 615 then (if j = 614 then 0x803ff7c132a6ec1779a5606ef9d14ca3d42 else 0) else (if j = 615 then 0x803ff7d537a971c6617c61edaa093ca913f else 0)))) else (if j < 647 then (if j < 629 then (if j < 617 then (if j = 616 then 0x803ff80cd38d3967917f682ef9911aa216c else 0) else (if j = 617 then 0x803ff770858dfc57b5bc56f0fa2d18a954a else 0)) else (if j < 646 then (if j = 629 then 0x80359545677b941ffe125e1e15d5eedd5c4 else 0) else (if j = 646 then 0x8000176a199dd8ca6172822118f5969b1af else 0))) else (if j < 650 then (if j < 648 then (if j = 647 then 0x8000163a699556abd15682e0d8cd8a99dcb else 0) else (if j = 648 then 0x8000160e619290dc3db5862068d191975c8 else 0)) else (if j < 651 then (if j = 650 then 0x8000172a089f8fcc4d9f87df68f59c9b9ae else 0) else (if j = 651 then 0x8000175e12a2505b45b5856079259e989a4 else 0))))) else (if j < 765 then (if j < 712 then (if j < 671 then (if j < 670 then (if j = 652 then 0x800017161b9392ba620b87a0b8e5a1955af else 0) else (if j = 670 then 0x803ff82dcc6a9386af993fe237f29b55ee9 else 0)) else (if j < 711 then (if j = 671 then 0x803ff769f5549ca76f394424588a8252ab9 else 0) else (if j = 711 then 0x800014c9159966f9b27869d6489dfc97a79 else 0))) else (if j < 762 then (if j < 759 then (if j = 712 then 0x8000127ccdbee8da42796857388de39de7c else 0) else (if j = 759 then 0x800019014b9ca8557623b08d891e7d4f662 else 0)) else (if j < 763 then (if j = 762 then 0x80001745bd90e719e14ab2ce8866685c24e else 0) else (if j = 763 then 0x8000174dda5626c92e456f14a8ca1491a6e else 0)))) else (if j < 771 then (if j < 769 then (if j < 768 then (if j = 765 then 0x80012ade6c0069d826397692a8fa2789a6d else 0) else (if j = 768 then 0x8000148d8a8965da124e6c95d8a1fa98a71 else 0)) else (if j < 770 then (if j = 769 then 0x800016c15276a4d95e7f6a9538b20a93e7e else 0) else (if j = 770 then 0x800014d5439463ea0a766a55d89df299a7f else 0))) else (if j < 773 then (if j < 772 then (if j = 771 then 0x800012e95d9e66ca46746b95c891ee99e84 else 0) else (if j = 772 then 0x80001589e35ca639fe6b6e53b8aa0b94e81 else 0)) else (if j < 774 then (if j = 773 then 0x80001435ba83238a7a5b6d150899f399e7c else 0) else (if j < 775 then (if j = 774 then 0x800012517ba4656ace5b69d68891dd9ea7c else 0) else (if j = 775 then 0x80001541997ee69956606dd5a8b20093678 else 0)))))))

private theorem pass000 :
    segment (fun k => checkPair 601 oHint uHint (601+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 601 oHint uHint (601+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 601 oHint uHint (601+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 601 oHint uHint (601+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 601 oHint uHint (601+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 601 oHint uHint (601+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 601 oHint uHint (601+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 601 oHint uHint (601+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 601 oHint uHint (601+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 601 oHint uHint (601+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 601 oHint uHint (601+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 601 oHint uHint (601+k)) 176 6 := by
  decide +kernel


theorem checked : Rows 601 602 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment pass048 (append_segment pass064 pass080))) (append_segment (append_segment pass096 (append_segment pass112 pass128)) (append_segment pass144 (append_segment pass160 pass176))))

end Row601

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
