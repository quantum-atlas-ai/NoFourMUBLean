import MUB6Joint.PilotBox.Cap2346CubicCap.Part00
import MUB6Joint.PilotBox.Cap2346CubicCap.Part01
import MUB6Joint.PilotBox.Cap2346CubicCap.Part02
import MUB6Joint.PilotBox.Cap2346CubicCap.Part03
import MUB6Joint.PilotBox.Cap2346CubicCap.Part04
import MUB6Joint.PilotBox.Cap2346CubicCap.Part05
import MUB6Joint.PilotBox.Cap2346CubicCap.Part06
import MUB6Joint.PilotBox.Cap2346CubicCap.Part07
import MUB6Joint.PilotBox.Cap2346CubicCap.Part08
import MUB6Joint.PilotBox.Cap2346CubicCap.Part09
import MUB6Joint.PilotBox.Cap2346CubicCap.Part10
import MUB6Joint.PilotBox.Cap2346CubicCap.Part11
import MUB6Joint.PilotBox.Cap2346CubicCap.Part12
import MUB6Joint.PilotBox.Cap2346CubicCap.Part13
import MUB6Joint.PilotBox.Cap2346CubicCap.Part14
import Mathlib.Tactic.FinCases
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 50000
set_option maxHeartbeats 0

namespace MUB6Joint.PilotBox.Cap2346CubicCap.Joined
open CapBoxRange CapBoxTree

private theorem join_checked (test : Fin 3 → Box → Bool)
    (b : Box) (i : Fin 4) (l r : Tree) {bL bR : Box}
    (hl : check test bL l = true) (hr : check test bR r = true)
    (el : left b i (midpoint b i) = bL) (er : right b i (midpoint b i) = bR) :
    check test b (.branch i l r) = true := by
  change (check test (left b i (midpoint b i)) l &&
    check test (right b i (midpoint b i)) r) = true
  rw [el, er]
  exact Bool.and_eq_true_iff.mpr ⟨hl, hr⟩

/-- Read both children of the cap subdivision at node 69. -/
def node69 : Tree := .branch 0 tree01 tree02

/-- Both of the original half-boxes pass the finite checker. -/
theorem passNode69 : check cubicTest (![⟨-4294967296,0⟩, ⟨-4294967296,0⟩, ⟨-4294967296,0⟩, ⟨0,4294967296⟩] : Box) node69 = true := by
  exact join_checked cubicTest _ 0 tree01 tree02 pass01 pass02
    (by funext j; fin_cases j <;> rfl) (by funext j; fin_cases j <;> rfl)

/-- Read both children of the cap subdivision at node 3. -/
def node3 : Tree := .branch 3 tree00 node69

/-- Both of the original half-boxes pass the finite checker. -/
theorem passNode3 : check cubicTest (![⟨-4294967296,0⟩, ⟨-4294967296,0⟩, ⟨-4294967296,0⟩, ⟨-4294967296,4294967296⟩] : Box) node3 = true := by
  exact join_checked cubicTest _ 3 tree00 node69 pass00 passNode69
    (by funext j; fin_cases j <;> rfl) (by funext j; fin_cases j <;> rfl)

/-- Read both children of the cap subdivision at node 2. -/
def node2 : Tree := .branch 2 node3 tree03

/-- Both of the original half-boxes pass the finite checker. -/
theorem passNode2 : check cubicTest (![⟨-4294967296,0⟩, ⟨-4294967296,0⟩, ⟨-4294967296,4294967296⟩, ⟨-4294967296,4294967296⟩] : Box) node2 = true := by
  exact join_checked cubicTest _ 2 node3 tree03 passNode3 pass03
    (by funext j; fin_cases j <;> rfl) (by funext j; fin_cases j <;> rfl)

/-- Read both children of the cap subdivision at node 446. -/
def node446 : Tree := .branch 0 tree05 tree06

/-- Both of the original half-boxes pass the finite checker. -/
theorem passNode446 : check cubicTest (![⟨-4294967296,0⟩, ⟨0,4294967296⟩, ⟨-4294967296,0⟩, ⟨0,4294967296⟩] : Box) node446 = true := by
  exact join_checked cubicTest _ 0 tree05 tree06 pass05 pass06
    (by funext j; fin_cases j <;> rfl) (by funext j; fin_cases j <;> rfl)

/-- Read both children of the cap subdivision at node 390. -/
def node390 : Tree := .branch 3 tree04 node446

/-- Both of the original half-boxes pass the finite checker. -/
theorem passNode390 : check cubicTest (![⟨-4294967296,0⟩, ⟨0,4294967296⟩, ⟨-4294967296,0⟩, ⟨-4294967296,4294967296⟩] : Box) node390 = true := by
  exact join_checked cubicTest _ 3 tree04 node446 pass04 passNode446
    (by funext j; fin_cases j <;> rfl) (by funext j; fin_cases j <;> rfl)

/-- Read both children of the cap subdivision at node 660. -/
def node660 : Tree := .branch 1 tree08 tree09

/-- Both of the original half-boxes pass the finite checker. -/
theorem passNode660 : check cubicTest (![⟨-4294967296,-2147483648⟩, ⟨0,4294967296⟩, ⟨0,4294967296⟩, ⟨0,4294967296⟩] : Box) node660 = true := by
  exact join_checked cubicTest _ 1 tree08 tree09 pass08 pass09
    (by funext j; fin_cases j <;> rfl) (by funext j; fin_cases j <;> rfl)

/-- Read both children of the cap subdivision at node 659. -/
def node659 : Tree := .branch 0 node660 tree10

/-- Both of the original half-boxes pass the finite checker. -/
theorem passNode659 : check cubicTest (![⟨-4294967296,0⟩, ⟨0,4294967296⟩, ⟨0,4294967296⟩, ⟨0,4294967296⟩] : Box) node659 = true := by
  exact join_checked cubicTest _ 0 node660 tree10 passNode660 pass10
    (by funext j; fin_cases j <;> rfl) (by funext j; fin_cases j <;> rfl)

/-- Read both children of the cap subdivision at node 657. -/
def node657 : Tree := .branch 3 tree07 node659

/-- Both of the original half-boxes pass the finite checker. -/
theorem passNode657 : check cubicTest (![⟨-4294967296,0⟩, ⟨0,4294967296⟩, ⟨0,4294967296⟩, ⟨-4294967296,4294967296⟩] : Box) node657 = true := by
  exact join_checked cubicTest _ 3 tree07 node659 pass07 passNode659
    (by funext j; fin_cases j <;> rfl) (by funext j; fin_cases j <;> rfl)

/-- Read both children of the cap subdivision at node 389. -/
def node389 : Tree := .branch 2 node390 node657

/-- Both of the original half-boxes pass the finite checker. -/
theorem passNode389 : check cubicTest (![⟨-4294967296,0⟩, ⟨0,4294967296⟩, ⟨-4294967296,4294967296⟩, ⟨-4294967296,4294967296⟩] : Box) node389 = true := by
  exact join_checked cubicTest _ 2 node390 node657 passNode390 passNode657
    (by funext j; fin_cases j <;> rfl) (by funext j; fin_cases j <;> rfl)

/-- Read both children of the cap subdivision at node 1. -/
def node1 : Tree := .branch 1 node2 node389

/-- Both of the original half-boxes pass the finite checker. -/
theorem passNode1 : check cubicTest (![⟨-4294967296,0⟩, ⟨-4294967296,4294967296⟩, ⟨-4294967296,4294967296⟩, ⟨-4294967296,4294967296⟩] : Box) node1 = true := by
  exact join_checked cubicTest _ 1 node2 node389 passNode2 passNode389
    (by funext j; fin_cases j <;> rfl) (by funext j; fin_cases j <;> rfl)

/-- Read both children of the cap subdivision at node 1097. -/
def node1097 : Tree := .branch 2 tree11 tree12

/-- Both of the original half-boxes pass the finite checker. -/
theorem passNode1097 : check cubicTest (![⟨0,4294967296⟩, ⟨-4294967296,0⟩, ⟨-4294967296,4294967296⟩, ⟨-4294967296,4294967296⟩] : Box) node1097 = true := by
  exact join_checked cubicTest _ 2 tree11 tree12 pass11 pass12
    (by funext j; fin_cases j <;> rfl) (by funext j; fin_cases j <;> rfl)

/-- Read both children of the cap subdivision at node 1300. -/
def node1300 : Tree := .branch 2 tree13 tree14

/-- Both of the original half-boxes pass the finite checker. -/
theorem passNode1300 : check cubicTest (![⟨0,4294967296⟩, ⟨0,4294967296⟩, ⟨-4294967296,4294967296⟩, ⟨-4294967296,4294967296⟩] : Box) node1300 = true := by
  exact join_checked cubicTest _ 2 tree13 tree14 pass13 pass14
    (by funext j; fin_cases j <;> rfl) (by funext j; fin_cases j <;> rfl)

/-- Read both children of the cap subdivision at node 1096. -/
def node1096 : Tree := .branch 1 node1097 node1300

/-- Both of the original half-boxes pass the finite checker. -/
theorem passNode1096 : check cubicTest (![⟨0,4294967296⟩, ⟨-4294967296,4294967296⟩, ⟨-4294967296,4294967296⟩, ⟨-4294967296,4294967296⟩] : Box) node1096 = true := by
  exact join_checked cubicTest _ 1 node1097 node1300 passNode1097 passNode1300
    (by funext j; fin_cases j <;> rfl) (by funext j; fin_cases j <;> rfl)

/-- Read both children of the cap subdivision at node 0. -/
def node0 : Tree := .branch 0 node1 node1096

/-- Both of the original half-boxes pass the finite checker. -/
theorem passNode0 : check cubicTest (![⟨-4294967296,4294967296⟩, ⟨-4294967296,4294967296⟩, ⟨-4294967296,4294967296⟩, ⟨-4294967296,4294967296⟩] : Box) node0 = true := by
  exact join_checked cubicTest _ 0 node1 node1096 passNode1 passNode1096
    (by funext j; fin_cases j <;> rfl) (by funext j; fin_cases j <;> rfl)

/-- The complete source-cube subdivision from the exact weighted cubic replay. -/
def subdivision : Tree := node0

/-- The weighted cubic subdivision succeeds on all four original direction coordinates. -/
theorem checked : check cubicTest (![⟨-4294967296,4294967296⟩, ⟨-4294967296,4294967296⟩, ⟨-4294967296,4294967296⟩, ⟨-4294967296,4294967296⟩] : Box) subdivision = true :=
  passNode0

#print axioms checked
run_cmd do
  for ax in ← Lean.collectAxioms ``checked do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"

end MUB6Joint.PilotBox.Cap2346CubicCap.Joined
