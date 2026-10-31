import QuantumAlgorithmOpenQuestion.OpenQuestions.MUB6.MUB6RationalKrawczyk
import QuantumAlgorithmOpenQuestion.OpenQuestions.MUB6.MUB6PhaseJacobian
open QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis
open QuantumAlgorithm.OpenQuestions.OrderedSearch.TiSdpBridge
open QuantumAlgorithm.OpenQuestions.OrderedSearch.TiSdpBridge.Box

namespace Tests.MUB6KrawczykRegression
open QuantumAlgorithm QuantumAlgorithm.MUB6Root
open scoped Matrix

def parent : Box (Fin 1) := ⟨fun _ => 1,fun _ => 2⟩
def quadratic (x : Vec 1) : Vec 1 := fun i => x i ^ 2-2
def qJac (x : Vec 1) : Mat 1 := fun i _ => 2*x i

def qWitness : Witness 1 where
  M := fun _ _ => 1/3
  f := fun _ => 1/4
  fr := fun _ => 0
  C := fun _ _ => 3
  D := fun _ _ => 1

theorem q_deriv : AlongDerivative quadratic qJac := by
  intro m x t i
  fin_cases i
  have h := ((((hasDerivAt_id t).mul_const (x 0-m 0)).const_add (m 0)).pow 2).sub_const 2
  simpa [quadratic,qJac,line] using h

theorem q_bounds : Bounds quadratic qJac parent qWitness := by
  constructor
  · intro i; norm_num [quadratic,parent,qWitness,MUB6Root.midpoint]
  · intro x hx i j
    have hh := hx i
    norm_num [parent] at hh
    norm_num [qJac,qWitness]
    rw [abs_le]
    constructor <;> linarith

example : (imageBox parent qWitness).lower 0 = 5/4 := by decide +kernel
example : (imageBox parent qWitness).upper 0 = 19/12 := by decide +kernel
example (x : Vec 1) (hx : parent.Contains x) (hz : quadratic x=0) :
    (imageBox parent qWitness).Contains x :=
  image_contains_zero quadratic qJac q_deriv parent qWitness (by decide) q_bounds x hx hz

/-- A singular M=0 is sound and deliberately cannot discard any part of the input interval. -/
example : imageBox parent {qWitness with M := 0} = parent := by
  apply congrArg₂ QuantumAlgorithm.OpenQuestions.OrderedSearch.TiSdpBridge.Box.mk
  · funext i; fin_cases i; decide +kernel
  · funext i; fin_cases i; decide +kernel

example : ¬ valid parent {qWitness with D := fun _ _ => -1} := by decide +kernel

/-- Actual MUB equations instantiate the derivative hypothesis; numerical bounds remain explicit. -/
example (H : QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis.MatrixSix) (b : Box (Fin 5)) (w : Witness 5)
    (hv : valid b w) (hb : Bounds (residual H) (jacobian H) b w)
    (θ : Vec 5) (hθ : b.Contains θ) (hsol : MUB6Phase.Exact.PhaseSolution H θ) :
    (imageBox b w).Contains θ :=
  image_contains_zero (residual H) (jacobian H) (residual_along_derivative H)
    b w hv hb θ hθ (phaseSolution_zero H θ hsol)

#print axioms QuantumAlgorithm.MUB6Root.image_contains_zero
#print axioms QuantumAlgorithm.MUB6Root.residual_along_derivative
end Tests.MUB6KrawczykRegression
