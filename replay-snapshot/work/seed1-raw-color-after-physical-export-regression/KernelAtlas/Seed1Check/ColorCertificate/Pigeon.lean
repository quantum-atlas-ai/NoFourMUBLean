import Lean.Elab.Command
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.Seed1Check.ColorCertificate

private def everyFive (p : Nat → Bool) : Bool := (List.range 5).all p

private theorem atFive {p : Nat → Bool} (h : everyFive p = true) (i : Fin 5) : p i = true :=
  (List.all_eq_true.mp h) i.val (List.mem_range.mpr i.isLt)

private def repeats (a b c d e f : Nat) : Bool :=
  (a == b) || ((a == c) || ((a == d) || ((a == e) || ((a == f) || ((b == c) || ((b == d) || ((b == e) || ((b == f) || ((c == d) || ((c == e) || ((c == f) || ((d == e) || ((d == f) || ((e == f)))))))))))))))

private theorem pigeonTable : everyFive (fun a => everyFive (fun b => everyFive (fun c => everyFive (fun d => everyFive (fun e => everyFive (fun f => repeats a b c d e f)))))) = true := by decide +kernel

/-- Among six specified indices at least two have the same one of five colors. -/
theorem repeatSix (f : Fin 6 → Fin 5) : ∃ i j : Fin 6, i ≠ j ∧ f i = f j := by
  have h := (atFive (atFive (atFive (atFive (atFive (atFive pigeonTable (f 0)) (f 1)) (f 2)) (f 3)) (f 4)) (f 5))
  simp only [repeats, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact ⟨0, 1, by decide, Fin.ext h⟩
  · exact ⟨0, 2, by decide, Fin.ext h⟩
  · exact ⟨0, 3, by decide, Fin.ext h⟩
  · exact ⟨0, 4, by decide, Fin.ext h⟩
  · exact ⟨0, 5, by decide, Fin.ext h⟩
  · exact ⟨1, 2, by decide, Fin.ext h⟩
  · exact ⟨1, 3, by decide, Fin.ext h⟩
  · exact ⟨1, 4, by decide, Fin.ext h⟩
  · exact ⟨1, 5, by decide, Fin.ext h⟩
  · exact ⟨2, 3, by decide, Fin.ext h⟩
  · exact ⟨2, 4, by decide, Fin.ext h⟩
  · exact ⟨2, 5, by decide, Fin.ext h⟩
  · exact ⟨3, 4, by decide, Fin.ext h⟩
  · exact ⟨3, 5, by decide, Fin.ext h⟩
  · exact ⟨4, 5, by decide, Fin.ext h⟩

#print axioms repeatSix
end NoFourMUBs.KernelAtlas.Seed1Check.ColorCertificate
