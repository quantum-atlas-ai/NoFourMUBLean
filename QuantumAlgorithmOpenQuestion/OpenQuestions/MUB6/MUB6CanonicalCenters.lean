import QuantumAlgorithmOpenQuestion.OpenQuestions.MUB6.MUB6CanonicalReconstruction
set_option backward.isDefEq.respectTransparency false
open QatlibDev.OpenQuestions.Mub6Maximum.ThreeBasis

/-! Exact rational centers; no floating-point approximation is trusted. -/
namespace Qatlib.MUBReducedCover.Canonical
open MUB
open scoped Matrix

abbrev ActiveSlot := (Fin 4 × Fin 4) ⊕ (Fin 5 × Fin 5)
def activeSlot : ActiveSlot → Slot
  | .inl p => .inl p
  | .inr p => .inr (.inl p)
noncomputable def target : ActiveSlot → ℂ
  | .inl (i,j) => targetP i j
  | .inr (i,j) => targetY i j

def s : ℚ := 866025403784438647 / 1000000000000000000
def centerError : ℚ := 1 / 1000000000000000000
private def oneQ : ℚ × ℚ := (1,0)
private def iQ : ℚ × ℚ := (0,1)
private def omegaQ : ℚ × ℚ := (-1/2,s)
private def omegaBarQ : ℚ × ℚ := (-1/2,-s)
private def timesI (a : ℚ × ℚ) : ℚ × ℚ := (-a.2,a.1)
private def hQ : Matrix (Fin 6) (Fin 6) (ℚ × ℚ) :=
  !![oneQ,oneQ,oneQ,oneQ,oneQ,oneQ;
     oneQ,omegaQ,omegaBarQ,oneQ,omegaQ,omegaBarQ;
     oneQ,omegaBarQ,omegaQ,oneQ,omegaBarQ,omegaQ;
     oneQ,oneQ,oneQ,-oneQ,-oneQ,-oneQ;
     oneQ,omegaQ,omegaBarQ,-oneQ,-omegaQ,-omegaBarQ;
     oneQ,omegaBarQ,omegaQ,-oneQ,-omegaBarQ,-omegaQ]
private def kQ : Matrix (Fin 6) (Fin 6) (ℚ × ℚ) :=
  !![oneQ,oneQ,oneQ,oneQ,oneQ,oneQ;
     omegaQ,omegaBarQ,oneQ,omegaQ,omegaBarQ,oneQ;
     omegaQ,oneQ,omegaBarQ,omegaQ,oneQ,omegaBarQ;
     iQ,iQ,iQ,-iQ,-iQ,-iQ;
     timesI omegaQ,timesI omegaBarQ,iQ,-timesI omegaQ,-timesI omegaBarQ,-iQ;
     timesI omegaQ,iQ,timesI omegaBarQ,-timesI omegaQ,-iQ,-timesI omegaBarQ]

def rationalPair : ActiveSlot → ℚ × ℚ
  | .inl (i,j) => hQ i.castSucc.succ j.castSucc.succ
  | .inr (i,j) => kQ i.succ j.castSucc
def center (a : ActiveSlot) (part : Bool) : ℚ :=
  if part then (rationalPair a).2 else (rationalPair a).1

private theorem sqrt_three_enclosure :
    (1732050807568877293 / 1000000000000000000 : ℝ) ≤ Real.sqrt 3 ∧
    Real.sqrt 3 ≤ (1732050807568877294 / 1000000000000000000 : ℝ) := by
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  have hp := Real.sqrt_nonneg (3 : ℝ)
  constructor <;> nlinarith

/-- Both signs and the I rotations of the algebraic entries have verified centers. -/
theorem center_accurate (a : ActiveSlot) (part : Bool) :
    |(center a part : ℝ) - (if part then (target a).im else (target a).re)| ≤
      (centerError : ℝ) := by
  obtain ⟨hl,hu⟩ := sqrt_three_enclosure
  rcases a with ⟨i,j⟩ | ⟨i,j⟩ <;> fin_cases i <;> fin_cases j <;> cases part <;>
    norm_num [center, rationalPair, target, targetP, targetY, H, K, omega, omegaBar,
      hQ, kQ, oneQ, iQ, omegaQ, omegaBarQ, timesI, s, centerError]
  all_goals simp [abs_le]
  all_goals constructor <;> linarith

theorem center_in_unit_interval (a : ActiveSlot) (part : Bool) :
    (-1 : ℚ) ≤ center a part ∧ center a part ≤ 1 := by
  rcases a with ⟨i,j⟩ | ⟨i,j⟩ <;> fin_cases i <;> fin_cases j <;> cases part <;>
    norm_num [center, rationalPair, hQ, kQ, oneQ, iQ, omegaQ, omegaBarQ, timesI, s]
  all_goals simp
  all_goals norm_num

end Qatlib.MUBReducedCover.Canonical
