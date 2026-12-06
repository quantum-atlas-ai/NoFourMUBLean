"""Produce the exact zero-winding T0 lane for an original seed with a checked shell.

The rounded Gram generator checks the actual original cap and target; this
consumer additionally binds original cap positions to the released polar cap
table, the Selected target tag, and the actual source shell.  Target charts
are deliberately explicit parameters.  Nonzero winding and T1/T3 are not
accepted here.  Generated source still needs actual same-lock Lean replay.
"""
import argparse
import hashlib
import json
from pathlib import Path

from atlas_affine_transfers import read_atlas
from export_atlas_transfer_shard import keys
from export_compact_t0_rounded_shard import emit

def sha(f):
    return hashlib.sha256(f.read_bytes()).hexdigest()

def vec(xs):
    return '![' + ', '.join(map(str,xs)) + ']'

def generate(raw, seed, out):
    s=raw['seeds'][seed]
    assert s['o'] in (-1,1)
    caps=s['caps']['caps']; ncap=len(caps)
    entries=keys(raw,seed,seed+1)
    if not entries or any(any(r[4]) for r in entries):
        raise ValueError('requires nonempty all-zero winding T0 portion')
    assert all(r[0]==seed for r in entries)
    n=len(entries); namespace=f'Seed{seed}T0Boundary'; batch=seed//64*64
    d=out/'MUB6Joint/Mixed';d.mkdir(parents=True,exist_ok=True)
    r=emit(raw,seed,seed+1,d/f'RoundedT0Seed{seed}.lean')
    assert r['entries']==entries and r['count']==n
    cindex=vec(e[1] for e in entries);gindex=vec(e[2] for e in entries)
    dest=vec(f'⟨{e[3]}, by decide +kernel⟩' for e in entries)
    charts=vec(f'chart{e[3]}' for e in entries)
    text=f"""import MUB6Joint.Mixed.RoundedT0Seed{seed}
import MUB6Joint.Mixed.PhysicalT0Semantic
import MUB6Joint.Mixed.SelectedTargets.SeedBatch{batch:04}
import MUB6Joint.Seed{seed}ShellHcover
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
namespace MUB6Joint.{namespace}
open Matrix Hadamard6 NoFourMUBs NoFourMUBs.SeedAtlas
open NoFourMUBs.SeedAtlas.Mixed.EdgeX
open QatlibOpenQuestions.OpenQuestions.MUB6.AtlasAffineTransfer (ChartedEntry RationalChart)
open QatlibOpenQuestions.MUB6.SeedAtlas (Cap)
open QatlibOpenQuestions.MUB6.SeedAtlas.SourceData
open MUB6Joint.MixedFourier.AffineCaps (BoundT0 ChartMatches NamesCap)
open MUB6Joint.MixedFourier.AffineCaps.CompactT0.RoundedShard{seed}to{seed+1}
open MUB6Joint.Seed{seed}CapHcover (publishedCaps)
open MUB6Joint.Seed{seed}BallShell (P U t lamF ball)

abbrev Id := Mixed.Selected.Id
abbrev Method := Mixed.LocalMethod P U (Seed{seed}.radius : ℝ) (Seed{seed}.budget : ℝ) t lamF
def source : Id := ⟨{seed}, by decide +kernel⟩

def install (method : Method) (other : (j : Id) → j ≠ source → Mixed.SeedBallCert)
    (j : Id) : Mixed.SeedBallCert :=
  if h : j = source then ball method else other j h

theorem at_source (method : Method) (other : (j : Id) → j ≠ source → Mixed.SeedBallCert) :
    install method other source = ball method := by simp [install]

def capIndex : Fin {n} → Fin {ncap} := {cindex}
def groupIndex : Fin {n} → Nat := {gindex}
def dst : Fin {n} → Id := {dest}
def targetChart : Fin {n} → RationalChart := {charts}
abbrev entry (k : Fin {n}) : ChartedEntry := (rows k).row.charted
abbrev physicalCap (k : Fin {n}) : Cap := publishedCaps (capIndex k)

theorem original_entries : ∀ k : Fin {n},
    (entry k).seed = source.val.val ∧ (entry k).cap = (capIndex k).val ∧
    (entry k).group = groupIndex k ∧ (entry k).target = (dst k).val.val ∧
    (∀ i : Fin 4, (entry k).winding i = 0) ∧ (rows k).row.physicalCap = physicalCap k ∧
    Mixed.Selected.tags{seed:04}.get (Fin.cast (show {ncap} = Mixed.Selected.tags{seed:04}.length by decide +kernel) (capIndex k)) =
      ⟨groupIndex k, .T0, (dst k).val.val⟩ := by decide +kernel

theorem source_chart_at (k : Fin {n}) : (entry k).sourceChart = chart{seed} := by fin_cases k <;> rfl
theorem target_chart_at (k : Fin {n}) : (entry k).targetChart = targetChart k := by fin_cases k <;> rfl

theorem shell_matches (method : Method) : ChartMatches (ball method) chart{seed} := by
  refine ⟨fun i => ?_, fun i j => ?_, ?_, ?_⟩
  · have e : Seed{seed}.theta i = chart{seed}.center i := by fin_cases i <;> decide +kernel
    exact congrArg (fun q : ℚ => (q : ℝ)) e
  · have e : Seed{seed}.frame i j = chart{seed}.frame i j := by fin_cases i <;> fin_cases j <;> decide +kernel
    exact congrArg (fun q : ℚ => (q : ℝ)) e
  · have e : Seed{seed}.radius = chart{seed}.radius := by decide +kernel
    exact congrArg (fun q : ℚ => (q : ℝ)) e
  · change ({s['o']} : ℤ) = chart{seed}.orientation
    decide +kernel

def bound (method : Method) (other : (j : Id) → j ≠ source → Mixed.SeedBallCert)
    (k : Fin {n}) (target : ChartMatches (install method other (dst k)) (targetChart k)) :
    BoundT0 (install method other) (fun j : Id => j.val.val) source (capIndex k).val
      (groupIndex k) (physicalCap k) where
  target := dst k
  entry := entry k
  valid := (all_valid k).1
  named := by
    obtain ⟨_, _, _, _, _, hc, _⟩ := original_entries k
    rw [← hc]
    exact (all_valid k).2
  source_id := (original_entries k).1
  cap_id := (original_entries k).2.1
  group_id := (original_entries k).2.2.1
  target_id := (original_entries k).2.2.2.1
  source_chart := by
    rw [source_chart_at, at_source]
    exact shell_matches method
  target_chart := by
    rw [target_chart_at]
    exact target

theorem transfers (method : Method) (other : (j : Id) → j ≠ source → Mixed.SeedBallCert)
    (E : Fin 1 → NoFourMUBs.SeedAtlas.EdgeX.EdgeBallCert)
    (k : Fin {n}) (target : ChartMatches (install method other (dst k)) (targetChart k))
    (w : Fin 4 → ℝ) (hw : wnorm w = (install method other source).r)
    (hit : (physicalCap k).Hits (install method other source).r w) :
    SeedTargetEHolds (install method other) (Empty.elim : Empty → RecordCert) E source
      (.seed (.t0 (dst k) (entry k).winding)) w :=
  (bound method other k target).transfer Empty.elim E w hw hit

#print axioms transfers
run_cmd do
  for decl in [``original_entries, ``shell_matches, ``bound, ``transfers] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {{ax}}"
end MUB6Joint.{namespace}
"""
    target=d/f'{namespace}.lean';target.write_text(text)
    comp=[i for i in range(ncap) if i not in {e[1] for e in entries}]
    r.update({'consumer_sha256':sha(target),'cap_count':ncap,'remaining_caps':comp,'seed':seed,
              'source_orientation':s['o'],'actual_geometry_source':f'Seed{seed}ShellHcover',
              'status':'exact candidate; all source/cap/tag checks and transfers require kernel; target charts remain explicit'})
    (out/'manifest.json').write_text(json.dumps(r,indent=2)+'\n')
    return r

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('atlas',type=Path);p.add_argument('out',type=Path);p.add_argument('--seed',type=int,required=True)
    a=p.parse_args();r=generate(read_atlas(a.atlas),a.seed,a.out)
    print('Seed',a.seed,'T0',r['count'],'remaining',len(r['remaining_caps']))
