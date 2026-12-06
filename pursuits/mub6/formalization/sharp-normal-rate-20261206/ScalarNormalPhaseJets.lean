import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasPredictorJets
import Lean.Util.CollectAxioms
set_option autoImplicit false
set_option warningAsError true
open Polynomial
namespace QatlibOpenQuestions.MUB6.SeedAtlas.PredictorJets

/-- The normal derivative has the original centre weight multiplied by I times
the fixed normal phase difference.  All higher derivatives here are along
the parameter path, at zero normal displacement. -/
noncomputable def normalJet (z : ℂ) (a b d : ℝ) (n : Fin 6) (t : ℝ) : ℂ :=
  term (z * (Complex.I*(d:ℂ))) (a:ℂ) (b:ℂ) n (t:ℂ)

theorem normalJet_deriv (z : ℂ) (a b d t : ℝ) (n : Fin 5) :
    HasDerivAt (normalJet z a b d n.castSucc) (normalJet z a b d n.succ t) t :=
  (derivative_term (z * (Complex.I*(d:ℂ))) (a:ℂ) (b:ℂ) (t:ℂ) n).comp_ofReal

theorem normalJet_zero (z : ℂ) (a b d t : ℝ) :
    normalJet z a b d 0 t =
      z * (Complex.I * (d:ℂ)) * Complex.exp (Complex.I*((a:ℂ)*(t:ℂ)+(b:ℂ)*(t:ℂ)^2/2)) := by
  simp [normalJet,term,coeff]

theorem normalJet_first_at_zero (z : ℂ) (a b d : ℝ) :
    normalJet z a b d 1 0 = -(z*(a:ℂ)*(d:ℂ)) := by
  simp [normalJet,term,coeff]
  calc
    _ = z*(a:ℂ)*(d:ℂ)*(Complex.I^2) := by ring
    _ = _ := by rw [Complex.I_sq]; ring

theorem normalJet_second_at_zero (z : ℂ) (a b d : ℝ) :
    normalJet z a b d 2 0 =
      z*(-(b:ℂ)*(d:ℂ)-Complex.I*(a:ℂ)^2*(d:ℂ)) := by
  simp [normalJet,term,coeff]
  calc
    _ = z*((b:ℂ)*(d:ℂ)*Complex.I^2-Complex.I*(a:ℂ)^2*(d:ℂ)) := by ring
    _ = _ := by rw [Complex.I_sq]; ring

theorem normalJet_third (z : ℂ) (a b d t : ℝ) :
    normalJet z a b d 3 t =
      z*(Complex.I*(d:ℂ))*Complex.exp (Complex.I*((a:ℂ)*(t:ℂ)+(b:ℂ)*(t:ℂ)^2/2))*
        (-(3*(b:ℂ))*((a:ℂ)+(b:ℂ)*(t:ℂ))-Complex.I*((a:ℂ)+(b:ℂ)*(t:ℂ))^3) := by
  simp [normalJet,term,coeff]

#print axioms normalJet_deriv
#print axioms normalJet_second_at_zero
run_cmd do
  for d in [``normalJet_deriv,``normalJet_zero,``normalJet_first_at_zero,``normalJet_second_at_zero,``normalJet_third] do
    for ax in ← Lean.collectAxioms d do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do throwError "unexpected axiom {ax}"
end QatlibOpenQuestions.MUB6.SeedAtlas.PredictorJets
