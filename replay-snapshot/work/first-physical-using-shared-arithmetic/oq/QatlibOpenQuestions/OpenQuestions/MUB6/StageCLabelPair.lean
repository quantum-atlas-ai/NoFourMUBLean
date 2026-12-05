import MUB6Joint.FirstArithmetic.Labels
import QatlibOpenQuestions.OpenQuestions.MUB6.StageCDiscreteSupport
import QatlibOpenQuestions.OpenQuestions.MUB6.TaoTerminalMembership
import QatlibOpenQuestions.OpenQuestions.MUB6.StageCTerminalLabels
import Lean.Util.CollectAxioms

/-! Apply the discrete certificate to physical vectors about two actual cyclic midpoints.
oq_supports: mub6
-/

set_option autoImplicit false
set_option warningAsError true
namespace QatlibOpenQuestions.MUB6.StageCSupport

open TaoLinearEdge TaoQuadratic StageCTerminal



def PhaseLabel.contains (l : PhaseLabel) (v : Fin 6 → ℂ) : Prop :=
  ∃ (g : ℂ) (x : Fin 6 → ℝ), ‖g‖ = 1 ∧ Real.sqrt (∑ i, x i^2) ≤ (l.radius:ℝ) ∧
    ∀ i, v i = g * phasor (phase l.center i + x i)

def phaseIndices (a b : ℕ) (i : Fin 6) : Fin 576 :=
  ⟨((3*(digit b i-digit a i)) % 576).toNat, by omega⟩

theorem centre_difference (a b : ℕ) (i : Fin 6) :
    phasor (phase b i-phase a i) = gridPhase (phaseIndices a b) i := by
  let n : ℤ := 3*(digit b i - digit a i) / 576
  have hi : 3*(digit b i-digit a i) = ((phaseIndices a b i).val : ℤ) + 576*n := by
    dsimp [phaseIndices, n]
    omega
  have hr := congrArg (Int.cast : ℤ → ℝ) hi
  push_cast at hr
  have eqn : phase b i - phase a i = (phaseIndices a b i).val / (576:ℝ) + n := by
    dsimp only [phase]
    linarith only [hr]
  rw [eqn, phasor_add, phasor_int, mul_one]
  unfold phasor gridPhase TaoPhaseGrid.exactPhase
  push_cast
  ring_nf

def EdgeWitness.connects (w : EdgeWitness) (a b : PhaseLabel) : Bool := decide (
  (∀ i, w.indices i = phaseIndices a.center b.center i) ∧
  2*(314159266/10^8)*(a.radius + b.radius) ≤ w.angle)

private theorem physical_coordinates (w : EdgeWitness) (a b : PhaseLabel) (hc : w.connects a b = true)
    (f g : Fin 6 → ℂ) (hf : a.contains f) (hg : b.contains g) :
    ∃ (unit : ℂ) (h : Fin 6 → ℝ), ‖unit‖ = 1 ∧ Real.sqrt (∑ i,h i^2) ≤ (w.angle:ℝ) ∧
      (∑ i, star (f i)*g i) = unit * ∑ i, gridPhase w.indices i * rot (h i) := by
  obtain ⟨g₁,x,h₁,hx,fx⟩ := hf
  obtain ⟨g₂,y,h₂,hy,gy⟩ := hg
  obtain ⟨idx, time⟩ := of_decide_eq_true hc
  let h := fun i => 2*Real.pi*(y i-x i)
  refine ⟨star g₁*g₂, h, by rw [norm_mul,norm_star,h₁,h₂,one_mul], ?_, ?_⟩
  · have add := length_add y (fun i => -x i)
    simp only [← sub_eq_add_neg, neg_sq] at add
    have eqn : (∑ i, h i^2) = (2*Real.pi)^2 * ∑ i, (y i-x i)^2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => mul_pow (2*Real.pi) (y i-x i) 2
    rw [eqn, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity : 0 ≤ 2*Real.pi)]
    have radii : Real.sqrt (∑ i, (y i-x i)^2) ≤ (a.radius:ℝ)+b.radius := by linarith
    have t := (Rat.cast_le (K := ℝ)).mpr time
    push_cast at t
    exact (mul_le_mul (by linarith [Real.pi_lt_d20] : 2*Real.pi ≤ 2*(314159266/10^8)) radii
      (Real.sqrt_nonneg _) (by norm_num)).trans t
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    have ro : rot (h i) = phasor (y i-x i) := by
      unfold rot phasor
      exact congrArg Complex.exp (mul_comm _ _)
    have ph : gridPhase w.indices i = phasor (phase b.center i - phase a.center i) := by
      unfold gridPhase
      rw [idx i]
      exact (centre_difference a.center b.center i).symm
    rw [fx,gy,star_mul',star_phasor,ph,ro,← phasor_add]
    have e : phase b.center i - phase a.center i + (y i-x i) =
        -(phase a.center i+x i) + (phase b.center i+y i) := by ring
    rw [e, phasor_add (-(phase a.center i+x i)) _]
    ring

theorem EdgeWitness.excludes_orthogonal_labels (w : EdgeWitness) (a b : PhaseLabel)
    (check : w.check = true) (connects : w.connects a b = true) (reject : w.rejectsO = true)
    (f g : Fin 6 → ℂ) (hf : a.contains f) (hg : b.contains g) :
    ∑ i, star (f i)*g i ≠ 0 := by
  obtain ⟨c,h,unit,radius,eqn⟩ := physical_coordinates w a b connects f g hf hg
  rw [eqn]
  apply mul_ne_zero _ (w.no_orthogonal check reject h radius)
  intro hz
  rw [hz, norm_zero] at unit
  norm_num at unit

theorem EdgeWitness.excludes_unbiased_labels (w : EdgeWitness) (a b : PhaseLabel)
    (check : w.check = true) (connects : w.connects a b = true) (reject : w.rejectsU = true)
    (f g : Fin 6 → ℂ) (hf : a.contains f) (hg : b.contains g) :
    Complex.normSq (∑ i, star (f i)*g i) ≠ 6 := by
  obtain ⟨c,h,unit,radius,eqn⟩ := physical_coordinates w a b connects f g hf hg
  have hc : Complex.normSq c = 1 := by rw [Complex.normSq_eq_norm_sq,unit]; norm_num
  rw [eqn,Complex.normSq_mul,hc,one_mul]
  exact w.no_unbiased check reject h radius

run_cmd
  for decl in #[``EdgeWitness.excludes_orthogonal_labels, ``EdgeWitness.excludes_unbiased_labels] do
    for ax in (← Lean.collectAxioms decl) do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom in the physical Stage C edge application: {ax}"

end QatlibOpenQuestions.MUB6.StageCSupport
