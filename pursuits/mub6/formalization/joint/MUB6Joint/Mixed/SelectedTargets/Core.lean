import Lean.Elab.Command
import Lean.Util.CollectAxioms
import Init.Data.List.Lemmas

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.SeedAtlas.Mixed.Selected
def omitted : List Nat := [1892, 2747, 2748, 2751, 2760, 2762, 2763, 2764, 2765, 2766, 2767, 2768, 2769, 2770, 2771, 2772, 2773, 2774]
abbrev Id := {j : Fin 2775 // j.val ∉ omitted}

inductive Kind where
  | T0 | T1 | T3
  deriving DecidableEq

/-- The original cap group index, transfer kind and original target number.
The geometry of the cap and the transfer inequalities are separate proofs. -/
structure CapTag where
  groupIndex : Nat
  kind : Kind
  target : Nat
  deriving DecidableEq

def CapTag.valid (c : CapTag) : Bool :=
  match c.kind with
  | .T0 => decide (c.target < 2775 ∧ c.target ∉ omitted)
  | .T1 => decide (c.target < 2775 ∧ c.target ∉ omitted)
  | .T3 => decide (c.target = 0)

/-- Every checked original target can be named in the selected finite atlas. -/
def CapTag.toIndex (c : CapTag) (h : c.valid = true) : Sum Id (Fin 1) := by
  cases c with
  | mk g kind target =>
    cases kind
    · change decide (target < 2775 ∧ target ∉ omitted) = true at h
      have ht := of_decide_eq_true h
      exact .inl ⟨⟨target,ht.1⟩,ht.2⟩
    · change decide (target < 2775 ∧ target ∉ omitted) = true at h
      have ht := of_decide_eq_true h
      exact .inl ⟨⟨target,ht.1⟩,ht.2⟩
    · exact .inr 0

def RowClosed (r : List CapTag) : Prop := r.all CapTag.valid = true
instance (r : List CapTag) : Decidable (RowClosed r) := inferInstanceAs (Decidable (r.all CapTag.valid = true))

theorem RowClosed.append {a b : List CapTag} (ha : RowClosed a) (hb : RowClosed b) :
    RowClosed (a++b) := by
  unfold RowClosed at *
  rw [List.all_append,ha,hb]
  rfl

theorem RowClosed.tag_valid {r : List CapTag} (h : RowClosed r) (i : Fin r.length) :
    (r.get i).valid = true :=
  List.all_eq_true.mp h _ (List.get_mem r i)

/-- A cap index now gives an actual selected target, without creating any
certificate for an omitted seed. -/
def RowClosed.cap_target {r : List CapTag} (h : RowClosed r) (i : Fin r.length) :
    Sum Id (Fin 1) := (r.get i).toIndex (h.tag_valid i)

theorem selected_count :
    ((List.range 2775).filter (fun j => !omitted.contains j)).length = 2757 := by decide +kernel

#print axioms RowClosed.tag_valid
run_cmd do
  for d in [``RowClosed.tag_valid,``CapTag.toIndex,``selected_count] do
    for ax in ← Lean.collectAxioms d do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end NoFourMUBs.SeedAtlas.Mixed.Selected
