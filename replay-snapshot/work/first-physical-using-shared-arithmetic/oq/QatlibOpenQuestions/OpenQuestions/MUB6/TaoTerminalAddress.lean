module

public import QatlibOpenQuestions.OpenQuestions.MUB6.TaoTerminalGeometry
public import QatlibOpenQuestions.OpenQuestions.MUB6.TaoRefinedTransport

/-!
# Checking an original Tao retained code against an address in the published clusters
oq_supports: mub6
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace QatlibOpenQuestions.MUB6.TaoTerminal

/-- The first byte identifies the cluster and the remaining digits identify
the position in that cluster. The groups contain sixteen clusters each. -/
def addressed (groups : List (List Cluster)) (addr : Nat) : Option (Cluster × Nat) := do
  let group ← groups[(addr % 256)/16]?
  let c ← group[(addr % 256)%16]?
  let code ← c.bins[addr/256]?
  return (c, code)

theorem address_mem {groups : List (List Cluster)} {a : Nat} {c : Cluster} {b : Nat}
    (h : addressed groups a = some (c,b)) : c ∈ groups.flatten ∧ b ∈ c.bins := by
  simp only [addressed, bind, Option.bind_eq_some_iff] at h
  obtain ⟨grp, hg, c', hc, b', hb, endp⟩ := h
  change some (c', b') = some (c, b) at endp
  cases endp
  exact ⟨List.mem_flatten.mpr ⟨grp,List.mem_of_getElem? hg,List.mem_of_getElem? hc⟩,
    List.mem_of_getElem? hb⟩

def agrees (groups : List (List Cluster)) (a source : Nat) : Bool :=
  match addressed groups a with
  | none => false
  | some (_,b) => decide (∀ i : Fin 5, TaoStageCTerminal.digit b i.succ =
      ((2 * TaoRefined.component 96 source i + 1 : Nat) : Int))

theorem agrees_sound {groups : List (List Cluster)} {a source : Nat}
    (ok : agrees groups a source = true) :
    ∃ c ∈ groups.flatten, ∃ b ∈ c.bins, ∀ i : Fin 5, TaoStageCTerminal.digit b i.succ =
      ((2 * TaoRefined.component 96 source i + 1 : Nat) : Int) := by
  unfold agrees at ok
  cases h : addressed groups a with
  | none => simp [h] at ok
  | some pair =>
    obtain ⟨c,b⟩ := pair
    rw [h] at ok
    obtain ⟨hc,hb⟩ := address_mem h
    exact ⟨c,hc,b,hb,of_decide_eq_true ok⟩

end QatlibOpenQuestions.MUB6.TaoTerminal
