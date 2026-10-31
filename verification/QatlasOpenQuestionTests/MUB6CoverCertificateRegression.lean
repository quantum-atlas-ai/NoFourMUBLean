import QuantumAlgorithmOpenQuestion.OpenQuestions.MUB6.MUB6EntryOnlyLimitation
open QuantumAlgorithm.OpenQuestions.OrderedSearch.TiSdpBridge
open QuantumAlgorithm.OpenQuestions.OrderedSearch.TiSdpBridge.Box
open QuantumAlgorithm.OpenQuestions.OrderedSearch.TiSdpBridge.Certificate

/-! Strict consumers for closed-cover completeness and explicit rejection paths. -/
namespace Tests.MUB6CoverCertificateRegression

open QuantumAlgorithm QuantumAlgorithm.MUBCover

private def e : Entry := (0, 0, 0)
private def small : Box Coordinate := ⟨fun _ => -1 / 10, fun _ => 1 / 10⟩
private def smallTree : Certificate Coordinate Entry :=
  .split (e, false) 0 (.leaf e) (.leaf e)

attribute [local simp] check smallTree small e root rejectEntry center radius
  QuantumAlgorithm.OpenQuestions.OrderedSearch.TiSdpBridge.Box.left QuantumAlgorithm.OpenQuestions.OrderedSearch.TiSdpBridge.Box.right Function.update
  ComplexBox.rejectsUnbiased6TranslatedEither
  ComplexBox.rejectsUnbiased6Translated ComplexBox.rejectsUnbiased6TranslatedOutside

example : Fintype.card Coordinate = 216 := by norm_num

-- Genuine local certificate: both children exclude the exact 1/6 circle.
example : check rejectEntry small smallTree = true := by norm_num

-- Neither empty work nor an omitted sibling counts as coverage.
example : check rejectEntry small (.unresolved : Certificate Coordinate Entry) = false := rfl
example : check rejectEntry small (.split (e, false) 0 (.leaf e) .unresolved) = false := by
  norm_num
example : check rejectEntry small (.split (e, false) 0 .unresolved (.leaf e)) = false := by
  norm_num

-- An out-of-box cut is rejected even if both resulting leaf checks would pass.
example : check rejectEntry small (.split (e, false) (1 / 5) (.leaf e) (.leaf e)) = false := by
  norm_num

-- The actual global root remains ambiguous; do not misreport it as excluded.
example : check rejectEntry root (.leaf e) = false := by norm_num
example : check rejectEntry root (.split (e, false) 0 (.leaf e) (.leaf e)) = false := by
  norm_num

-- A cut on an endpoint still covers its degenerate child without losing the face.
example : check rejectEntry small (.split (e, false) (-1 / 10) (.leaf e) (.leaf e)) = true := by
  norm_num

example (x : Coordinate → ℝ) (hx : small.Contains x) :
    (small.left (e, false) 0).Contains x ∨ (small.right (e, false) 0).Contains x :=
  contains_left_or_right small x hx (e, false) 0

-- The shared splitting face belongs to BOTH children, not an open gap.
example : (small.left (e, false) 0).Contains (fun _ => 0) ∧
    (small.right (e, false) 0).Contains (fun _ => 0) := by
  constructor <;> intro p <;> by_cases hp : p = (e, false)
  all_goals norm_num [QuantumAlgorithm.OpenQuestions.OrderedSearch.TiSdpBridge.Box.left, QuantumAlgorithm.OpenQuestions.OrderedSearch.TiSdpBridge.Box.right, small, Function.update, hp]
  all_goals split_ifs <;> norm_num

example (t : Triple) (ht : Feasible t) : root.Contains (coordinates t) :=
  root_contains t ht

example (t : Triple) (ht : small.Contains (coordinates t)) : ¬ Feasible t :=
  check_sound coordinates Feasible rejectEntry rejectEntry_sound
    smallTree small (by norm_num) t ht

-- The original proposition is reached only WITH a validated full-root input.
example (c : Certificate Coordinate Entry) (hc : check rejectEntry root c = true) :
    ¬ MUB.FourBasesExist := not_fourBasesExist_of_entry_certificate c hc

example {ω : Type*} (reject : Box Coordinate → ω → Bool)
    (hs : ∀ b w t, reject b w = true → b.Contains (coordinates t) → ¬ Feasible t)
    (c : Certificate Coordinate ω) (hc : check reject root c = true) :
    ¬ MUB.FourBasesExist := not_fourBasesExist_of_certificate reject hs c hc

#print axioms QuantumAlgorithm.OpenQuestions.OrderedSearch.TiSdpBridge.contains_left_or_right
#print axioms QuantumAlgorithm.OpenQuestions.OrderedSearch.TiSdpBridge.check_sound
#print axioms QuantumAlgorithm.MUBCover.root_contains
#print axioms QuantumAlgorithm.MUBCover.rejectEntry_sound
#print axioms QuantumAlgorithm.MUBCover.not_fourBasesExist_of_certificate
#print axioms QuantumAlgorithm.MUBCover.not_fourBasesExist_of_entry_certificate

-- A proved limitation for every finite tree, not a timeout or finite experiment.
example (c : Certificate Coordinate Entry) : check rejectEntry root c = false :=
  entry_only_root_never_accepts c

example : flatMatrix ∉ Matrix.unitaryGroup (Fin 6) ℂ := flatMatrix_not_unitary

#print axioms QuantumAlgorithm.MUBCover.entry_only_root_never_accepts
#print axioms QuantumAlgorithm.MUBCover.flatMatrix_not_unitary

end Tests.MUB6CoverCertificateRegression
