"""Generate the exact released SeedBall frame certificate from frozen source data.

The checked packet is bound to SourceData.SeedN.storedU and the original
rational parameter matrix; no norm inferred from floating-point arithmetic.
"""
import argparse,gzip,hashlib,json
from pathlib import Path
from check_atlas_tangent_norms import (
    read_atlas,scaled_integers,gram_gap_positive,UPSTREAM,EXPECTED_SHA256
)
NORMS_SHA="dcd9eb789eacbda82b61395bc54d13b49ec55b38779e8354ad27740a632e50df"
PREFIX="QatlibOpenQuestions.OpenQuestions.MUB6."

def v(xs):return "!["+", ".join(map(str,xs))+"]"
def sha(f):return hashlib.sha256(f.read_bytes()).hexdigest()

def generate(norms,output,seed,source_module):
    assert sha(norms)==NORMS_SHA
    d=json.loads(gzip.decompress(norms.read_bytes()));seeds=read_atlas()
    assert (d["upstream"],d["atlas_sha256"])==(UPSTREAM,EXPECTED_SHA256)
    assert len(d["bounds"])==len(seeds)==2775 and 0<=seed<2775
    scale,rows,t,lam=scaled_integers(seeds[seed],d["bounds"][seed])
    assert gram_gap_positive(rows,lam) and all(gram_gap_positive(rows[j::6],t) for j in range(6))
    u="![\n  "+",\n  ".join(v([v(r) for r in rows[6*i:6*i+6]]) for i in range(6))+"\n]"
    src=f"""module
public import {source_module}
public import {PREFIX}TangentGramBounds
import Mathlib.Tactic.FinCases
import Lean.Util.CollectAxioms

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace QatlibOpenQuestions.MUB6.SeedAtlas.BallFrame.Seed{seed}
open QatlibOpenQuestions.MUB6.TangentGram
open NormalGram (lift)

def frame : Frame where
  den := {scale}
  u := {u}
  t := {t}
  lam := {lam}

theorem checked : frame.check = true := by decide +kernel

theorem source_entries : ∀ i j k, SourceData.Seed{seed}.storedU k i j =
    (frame.u i j k : ℚ)/frame.den := by
  intro i; fin_cases i <;> decide +kernel

theorem invertible : IsUnit (lift SourceData.Seed{seed}.frame).det := by
  have h : SourceData.Seed{seed}.frame.det ≠ 0 := by
    rw [Matrix.det_succ_row_zero]
    simp only [Fin.sum_univ_four, Matrix.det_fin_three]
    decide +kernel
  rw [isUnit_iff_ne_zero]
  change ((Rat.castHom ℝ).mapMatrix SourceData.Seed{seed}.frame).det ≠ 0
  rw [← (Rat.castHom ℝ).map_det SourceData.Seed{seed}.frame]
  change (SourceData.Seed{seed}.frame.det : ℝ) ≠ 0
  exact_mod_cast h

#print axioms checked
#print axioms source_entries
#print axioms invertible
run_cmd do
  for decl in [``checked,``source_entries,``invertible] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do throwError "unexpected axiom {{ax}}"
end QatlibOpenQuestions.MUB6.SeedAtlas.BallFrame.Seed{seed}
"""
    output.parent.mkdir(parents=True,exist_ok=True)
    output.write_text(src)
    return dict(seed=seed,atlas_sha256=EXPECTED_SHA256,norms_sha256=NORMS_SHA,source_module=source_module,
                source_sha256=sha(output),den=scale,column=t,full=lam)

if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("norms",type=Path);p.add_argument("output",type=Path);p.add_argument("--seed",type=int,required=True)
    p.add_argument("--source-module",required=True)
    a=p.parse_args();print(json.dumps(generate(a.norms,a.output,a.seed,a.source_module),indent=2))
