"""Apply the actual affine exclusion theorem directly in the mixed atlas."""

from pathlib import Path
import sys

from continue_proofs_dec03 import t, w


HELPER = '''namespace LocalMethod

/-- Use an exclusion on the original affine enclosure as a mixed-atlas local method. -/
def ofAffine {P : RMat6} {U : Fin 4 → RMat6} {r n t lamF : ℝ}
    (excl : ∀ (Q : RMat6) (N : Matrix I6 I6 ℤ) (w : Fin 4 → ℝ),
      wnorm w ≤ r → frob (Q - P - tang U w - wind N) ≤ n → ¬ QuartetEdge (phaseMat Q)) :
    LocalMethod P U r n t lamF := by
  apply LocalMethod.direct
  intro w ν hw hn
  refine excl (P + (tang U w + ν)) 0 w hw ?_
  have noWind : wind (0 : Matrix I6 I6 ℤ) = 0 := by
    ext i j
    simp [wind]
  have err : P + (tang U w + ν) - P - tang U w - wind 0 = ν := by
    rw [noWind, sub_zero]
    abel
  rwa [err]

#print axioms ofAffine
run_cmd do
  for ax in ← Lean.collectAxioms ``ofAffine do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"
end LocalMethod

'''


def direct_core(core):
    """Retain the original atlas fields and certify the direct local method."""
    marker = '/-- All original seed geometry'
    assert core.count(marker) == 1
    core = core.replace(marker, '''  | direct (excl : ∀ w ν, wnorm w ≤ r → frob ν ≤ n →
      ¬ QuartetEdge (phaseMat (P + (tang U w + ν))))

'''+HELPER+marker)
    marker = '/-- The image also excludes equivalent representatives.'
    assert core.count(marker) == 1
    core = core.replace(marker, '''  | direct excl =>
    obtain ⟨w,ν,hw,hn,he⟩ := S.enclosure hK
    exact fun hq => excl w ν hw hn (quartetEdge_of_equivalent he hq)

'''+marker)
    return core.replace('The two local methods exclude', 'The local methods exclude')


if __name__ == '__main__':
    candidate = Path(sys.argv[1]) if len(sys.argv) > 1 else t / 'DirectAffineConsumer.lean'
    base = w / 'pursuits/mub6/formalization/joint/MUB6Joint/Mixed/Core.lean'
    candidate.write_text(direct_core(base.read_text()))
