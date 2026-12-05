module

public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasCompletionGram
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# The released corner and completion in the OQ matrix representation

The candidate conditions use both Gram equations of the dephased 3 by 3 blocks. The forced lower block agrees with ForcedCompletion.forced.
oq_supports: mub6
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

section

open Matrix
namespace QatlibOpenQuestions.MUB6.SeedAtlas.PublishedFlat.Model
abbrev I3 := Fin 3
abbrev Mat3 := Matrix I3 I3 ℂ
abbrev Mat6 := Matrix (I3 ⊕ I3) (I3 ⊕ I3) ℂ
def EntrywiseUnit {r c : Type*} (H : Matrix r c ℂ) := ∀ i j, Complex.normSq (H i j)=1
def IsHadamard (H : Mat6) := EntrywiseUnit H ∧ H*Hᴴ=(6:ℂ) • (1:Mat6)
def corner (a b c d : ℂ) : Mat3 := !![1,1,1;1,a,b;1,c,d]
def sixI3 : Mat3 := (6:ℂ) • (1:Mat3)
def horizontalCandidates (E : Mat3) : Set Mat3 := {B | EntrywiseUnit B ∧ (∀ j,B 0 j=1) ∧ E*Eᴴ+B*Bᴴ=sixI3}
def verticalCandidates (E : Mat3) : Set Mat3 := {C | EntrywiseUnit C ∧ (∀ i,C i 0=1) ∧ Eᴴ*E+Cᴴ*C=sixI3}
noncomputable def forcedD (E B C : Mat3) := -C*Eᴴ*(B⁻¹)ᴴ
noncomputable def completion (E B C : Mat3) : Mat6 := Matrix.fromBlocks E B C (forcedD E B C)
theorem forcedD_eq (E B C : Mat3) : forcedD E B C = ForcedCompletion.forced B C E := by
  simp [forcedD,ForcedCompletion.forced,Matrix.conjTranspose_nonsing_inv]
end QatlibOpenQuestions.MUB6.SeedAtlas.PublishedFlat.Model

end
