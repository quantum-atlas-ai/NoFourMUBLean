import QuantumAlgorithmOpenQuestion.OpenQuestions.MUB6.MUB6RootCover
import QuantumAlgorithmOpenQuestion.OpenQuestions.MUB6.MUB6PhaseCoverConsumer
import QatlasOpenQuestionTests.MUB6KrawczykRegression
open QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision
open QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis
open QuantumAlgorithm.OpenQuestions.OrderedSearch.TiSdpBridge
open QuantumAlgorithm.OpenQuestions.OrderedSearch.TiSdpBridge.Box

namespace Tests.MUB6RootCoverRegression
open QuantumAlgorithm QuantumAlgorithm.MUB6Root
open MUB6KrawczykRegression

def boundCheck (b : Box (Fin 1)) (w : Witness 1) : Bool := decide
  (b.lower=parent.lower ∧ b.upper=parent.upper ∧ w.M=qWitness.M ∧
   w.f=qWitness.f ∧ w.fr=qWitness.fr ∧ w.C=qWitness.C ∧ w.D=qWitness.D)

theorem boundCheck_sound (b : Box (Fin 1)) (w : Witness 1) (h : boundCheck b w=true) :
    Bounds quadratic qJac b w := by
  rcases b with ⟨l,u⟩
  rcases w with ⟨M,f,fr,C,D⟩
  have hh := of_decide_eq_true h
  rcases hh with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  exact q_bounds

def targets (_ : Fin 1) : Box (Fin 1) := ⟨fun _ => 5/4,fun _ => 19/12⟩
def certificate : CoverTree 1 1 := .contract qWitness (.destination 0)
example : coverCheck targets boundCheck parent certificate=true := by decide +kernel
example (x : Vec 1) (hx : parent.Contains x) (hz : quadratic x=0) :
    (targets 0).Contains x := by
  obtain ⟨a,ha⟩ := coverCheck_sound quadratic qJac q_deriv targets boundCheck boundCheck_sound
    certificate parent (by decide +kernel) x hx hz
  fin_cases a
  exact ha

example : coverCheck targets boundCheck parent (.unresolved)=false := by decide +kernel
example : coverCheck targets boundCheck parent (.destination 0)=false := by decide +kernel
example : coverCheck targets boundCheck parent (.contract {qWitness with M:=0} (.destination 0))=false := by decide +kernel
example : coverCheck targets (fun _ _ => false) parent certificate=false := by decide +kernel
example : coverCheck targets boundCheck parent (.split 0 3 (.destination 0) (.destination 0))=false := by decide +kernel

def twoTargets (a : Fin 2) : Box (Fin 1) :=
  if a=0 then ⟨fun _ => 1,fun _ => 3/2⟩ else ⟨fun _ => 3/2,fun _ => 2⟩
example : coverCheck twoTargets boundCheck parent (.split 0 (3/2) (.destination 0) (.destination 1))=true := by decide +kernel
example : coverCheck twoTargets boundCheck parent (.split 0 (3/2) (.destination 0) .unresolved)=false := by decide +kernel
example : (parent.left 0 (3/2)).Contains (fun _ => (3/2 : ℝ)) ∧
    (parent.right 0 (3/2)).Contains (fun _ => (3/2 : ℝ)) := by
  constructor <;> intro i <;> fin_cases i <;> norm_num [parent,QuantumAlgorithm.OpenQuestions.OrderedSearch.TiSdpBridge.Box.left,QuantumAlgorithm.OpenQuestions.OrderedSearch.TiSdpBridge.Box.right]

example : coverCheck targets boundCheck (⟨fun _ => 2,fun _ => 1⟩ : Box (Fin 1)) .empty=true := by decide +kernel
example : coverCheck targets boundCheck (⟨fun _ => 1,fun _ => 1⟩ : Box (Fin 1)) .empty=false := by decide +kernel
example : phaseRootRadius < (22/7 : ℚ) := by decide +kernel
example : ¬ phaseRoot.Contains (fun _ => (37/10 : ℝ)) := by
  intro h
  have hh := (h 0).2
  norm_num [phaseRoot,phaseRootRadius] at hh
/-- Bind every premise of the physical cover consumer, not only its declaration name. -/
example (H : QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis.MatrixSix)
    (boundsCheck : Box (Fin 5) → Witness 5 → Bool)
    (hsound : ∀ b w, boundsCheck b w = true → Bounds (residual H) (jacobian H) b w)
    (c : CoverTree 5 48)
    (hcheck : coverCheck phaseTarget boundsCheck phaseRoot c = true)
    (B : Fin 4 → Fin 6 → QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.QState (Fin 6))
    (h0 : ∀ j, B 0 j = QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Ket j)
    (h1 : ∀ j, B 1 j = fun i => QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis.normalizeHadamard H i j) : ¬ QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis.IsFamily B :=
  no_four_of_checked_phase_cover H boundsCheck hsound c hcheck B h0 h1

#print axioms QuantumAlgorithm.MUB6Root.pi_lt_phaseRootRadius
#print axioms QuantumAlgorithm.MUB6Root.coverCheck_sound
#print axioms QuantumAlgorithm.MUB6Root.no_four_of_checked_phase_cover
end Tests.MUB6RootCoverRegression
