"""Generate append-only physical rows independent of the final adjacency graph.

The expensive checks import only the pinned physical input and reusable
IndependentRows/Segments. Graph-only binding modules are emitted once all
original rows are present. A partial output cannot provide the global Stage.
"""
import argparse
import hashlib
import json
from pathlib import Path

from emit_seed_physical_rows import load_graph, physical_input
from export_sc175_pair_checks import search_tree, join_proofs
from export_seed1_stagec_pairs import piece_proof
from export_sc175_color_cover import lean_table
from export_seed1_stagec_coloring import export_graph, PURSUIT

I = "KernelAtlas.X.SC175.UpperPairs.Independent"
S = "KernelAtlas.X.SC175.UpperPairs.IndependentSegments"


def write_once(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    if path.exists():
        if path.read_text() != value:
            raise ValueError(f"immutable source differs: {path}")
    else:
        path.write_text(value)


def generate(numeric, output, seed, trace_sha256, segments_per_file=4, color=False, cached=False):
    if segments_per_file < 1:
        raise ValueError("positive segments_per_file required")
    records, graphs, n, source = load_graph(numeric,seed,trace_sha256)
    if color and len(records)!=n:
        raise ValueError("color assembly requires every source row")
    hashes = {str(i):hashlib.sha256((numeric/f"PhysicalRow{i:04}.json").read_bytes()).hexdigest()
              for i in records}
    manifest = output/"independent-row-manifest.json"
    if manifest.exists():
        old = json.loads(manifest.read_text())
        if (old["seed"],old["trace_sha256"],old["source_sha256"],old["label_count"],old["segments_per_file"]) != (
                seed,trace_sha256,source,n,segments_per_file):
            raise ValueError("output identity differs")
        if old.get("cached",False)!=cached:
            raise ValueError("cache mode differs from immutable existing output")
        if any(hashes.get(i)!=h for i,h in old["witness_sha256"].items()):
            raise ValueError("row inputs may only be appended, not replaced")
        if "color" in old and not color:
            raise ValueError("preserve existing color assembly")
    prefix = f"KernelAtlas.Seed{seed}Check.IndependentRows"
    phys = f"KernelAtlas.Seed{seed}Check.PhysicalPairs"
    ns = "NoFourMUBs."+prefix
    dest = output/prefix.replace(".","/")
    phy = output/phys.replace(".","/")
    def emit(path, imports, body, audit=False):
        header = "".join(f"import {x}\n" for x in imports)
        if audit:
            header += "import Lean.Util.CollectAxioms\n"
        value = header+f"""
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace {ns}
open NoFourMUBs.KernelAtlas NoFourMUBs.{phys}
open NoFourMUBs.{I}

{body}
end {ns}
"""
        write_once(path,value)

    write_once(phy/"Input.lean", physical_input(numeric,n,"NoFourMUBs."+phys))
    cache_prefix=f"KernelAtlas.Seed{seed}Check.CachedLabels"
    cache_ns="NoFourMUBs."+cache_prefix
    if cached:
        emit(dest/"CacheBridge.lean",[phys+".Input",S,cache_prefix+".Binding"],f"""
open {cache_ns} (cache binding_eq)

def cachedTest (i keepO keepU : Nat) (oHint uHint : Nat → Nat) (k : Nat) : Bool :=
  CachedJoint.rowDecision tab cfg pq t2cfg tq2 labs2 cache keepO keepU i (i+k)
    (oHint (i+k)) (uHint (i+k))

private theorem checked_allNat_intro {{n : Nat}} {{f : Nat → Bool}}
    (h : ∀ i < n, f i = true) : allNat n f = true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (f n && allNat n f) = true
    exact Bool.and_eq_true_iff.mpr ⟨h _ (by omega), ih (fun i hi => h i (by omega))⟩

theorem cached_segment (i keepO keepU : Nat) (oHint uHint : Nat → Nat) (lo count : Nat)
    (hi : i < {n}) (hb : i+lo+count ≤ {n})
    (h : segment (cachedTest i keepO keepU oHint uHint) lo count) :
    segment (fun k => rowDecision tab cfg pq t2cfg tq2 labs2 keepO keepU i (i+k)
      (oHint (i+k)) (uHint (i+k))) lo count := by
  change allNat count (fun k => rowDecision tab cfg pq t2cfg tq2 labs2 keepO keepU i
    (i+(lo+k)) (oHint (i+(lo+k))) (uHint (i+(lo+k)))) = true
  apply checked_allNat_intro
  intro k hk
  have e := allNat_spec h k hk
  change CachedJoint.rowDecision tab cfg pq t2cfg tq2 labs2 cache keepO keepU i
    (i+(lo+k)) (oHint (i+(lo+k))) (uHint (i+(lo+k))) = true at e
  rwa [CachedJoint.rowDecision_eq tab cfg pq t2cfg tq2 labs2 cache keepO keepU i
    (i+(lo+k)) (oHint (i+(lo+k))) (uHint (i+(lo+k)))
    (binding_eq i (Nat.zero_le _) hi) (binding_eq _ (Nat.zero_le _) (by omega))] at e

#print axioms cached_segment
run_cmd do
  for ax in ← Lean.collectAxioms ``cached_segment do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
      throwError "unexpected axiom {{ax}}"
""",audit=True)
    for i,r in records.items():
        tag=f"Row{i:03}";mod=prefix+"."+tag;sub=dest/tag
        hints=[]
        for typ,name in (("O","oHint"),("U","uHint")):
            entries=sorted((int(j),int(k)) for j,k in r["joint_hints"][typ].items())
            hints.append(f"def keep{typ} : Nat := {hex(r['retained'][typ])}")
            hints.append(f"def {name} ({'j' if entries else '_'} : Nat) : Nat := {search_tree(entries)}")
        hints.append(f"""def test (k : Nat) : Bool :=
  rowDecision tab cfg pq t2cfg tq2 labs2 keepO keepU {i} ({i}+k) (oHint ({i}+k)) (uHint ({i}+k))""")
        emit(sub/"Hints.lean",[phys+".Input",S],f"namespace {tag}\n"+"\n".join(hints)+f"\nend {tag}")
        intervals=[(k,min(16,n-i-k)) for k in range(0,n-i,16)]
        imports=[]
        for a in range(0,len(intervals),segments_per_file):
            name=f"Part{a:03}";imports.append(mod+"."+name)
            body="\n".join(f"theorem pass{k:03} : segment test {k} {m} := by decide +kernel"
                           for k,m in intervals[a:a+segments_per_file])
            deps=[mod+".Hints"]
            if cached:
                deps.append(prefix+".CacheBridge")
                body="\n".join(
                    f"private theorem fast{k:03} : segment (cachedTest {i} keepO keepU oHint uHint) {k} {m} := by decide +kernel\n"
                    f"theorem pass{k:03} : segment test {k} {m} := by\n"
                    f"  exact cached_segment {i} keepO keepU oHint uHint {k} {m} (by decide) (by decide) fast{k:03}"
                    for k,m in intervals[a:a+segments_per_file])
            emit(sub/(name+".lean"),deps,f"namespace {tag}\n{body}\nend {tag}")
        combine=piece_proof(0,[m for _,m in intervals])
        emit(dest/(tag+".lean"),imports,f"""namespace {tag}
noncomputable def cert : RowCert tab cfg pq t2cfg tq2 labs2 {n} {i} :=
  ⟨keepO, keepU, oHint, uHint, by
    simpa only [segment, Nat.zero_add, test] using {combine}⟩
end {tag}""")
    result={"seed":seed,"trace_sha256":trace_sha256,"source_sha256":source,
            "label_count":n,"segments_per_file":segments_per_file,"witness_sha256":hashes,
            "rows":sorted(records),"complete":len(records)==n}
    if cached:result["cached"]=True
    if result["complete"]:
        # Only bindings import the global graph. Existing rational row objects
        # have no dependency on it and remain usable unchanged.
        graph=lean_table("orth",graphs["O"])+lean_table("cross",graphs["U"])
        from export_seed1_stagec_pairs import render,NAMESPACE
        write_once(phy/"Graph.lean",render([],graph).replace(NAMESPACE,"NoFourMUBs."+phys))
        bindings=dest/"Binding"
        typ=f"BoundRows tab cfg pq t2cfg tq2 labs2 {n} orth cross"
        for i in records:
            tag=f"Row{i:03}";intervals=[(k,min(16,n-i-k)) for k in range(0,n-i,16)]
            body=f"namespace Binding{tag}\n"
            body+=f"def test (k : Nat) : Bool := agrees orth cross {tag}.keepO {tag}.keepU {i} ({i}+k)\n"
            for k,m in intervals:
                body+=f"private theorem pass{k:03} : segment test {k} {m} := by decide +kernel\n"
            combine=piece_proof(0,[m for _,m in intervals])
            body+=f"""theorem checked : {typ} {i} {i+1} :=
  bound_one {tag}.cert (by simpa only [segment, Nat.zero_add, test] using {combine})
end Binding{tag}
"""
            emit(bindings/(tag+".lean"),[prefix+"."+tag,phys+".Graph"],body)
        blocks=[]
        for lo in range(0,n,24):
            hi=min(lo+24,n);tag=f"Block{lo:03}";blocks.append(tag)
            names=[f"Row{i:03}" for i in range(lo,hi)]
            combine=join_proofs(["Binding"+x+".checked" for x in names]).replace("(join ","(bound_join ")
            emit(bindings/(tag+".lean"),[prefix+".Binding."+x for x in names],f"theorem {tag}.checked : {typ} {lo} {hi} := {combine}")
        combine=join_proofs([x+".checked" for x in blocks]).replace("(join ","(bound_join ")
        q=chr(96)*2
        emit(bindings/"All.lean",[prefix+".Binding."+x for x in blocks],f"""theorem all_pairs : {typ} 0 {n} := {combine}

theorem ordered_pairs (b d : Fin labs2.length) (order : b ≤ d) :
    ∃ o u, NoFourMUBs.KernelAtlas.X.SC175.UpperPairs.decision tab cfg pq t2cfg tq2 labs2 orth cross b d o u = true :=
  ordered_of_bound_rows (by decide +kernel : labs2.length = {n}) all_pairs b d order

#print axioms ordered_pairs
run_cmd do
  for ax in ← Lean.collectAxioms {q}ordered_pairs do
    unless #[{q}propext, {q}Classical.choice, {q}Quot.sound].contains ax do
      throwError "unexpected axiom {{ax}}"
""",audit=True)
        if color:
            color_prefix=f"KernelAtlas.Seed{seed}Check.PhysicalColor"
            result["color"]=export_graph(output,graphs["O"],graphs["U"],color_prefix)
            template=(PURSUIT/"formalization/seed1-physical-20261205/sc175-upper-shared-geometry/KernelAtlas/Seed1Check/PhysicalPairs/Stage.lean").read_text()
            stage=template.replace("KernelAtlas.Seed1Check",f"KernelAtlas.Seed{seed}Check").replace("783",str(n))
            stage=stage.replace(f"import {phys}.Rows.All",f"import {prefix}.Binding.All")
            stage=stage.replace("(orth cross no_two_six)","(no_two_six)")
            stage=stage.replace("private theorem label_count",
                f"private theorem orth_eq : orth = NoFourMUBs.{color_prefix}.orth := rfl\n"
                f"private theorem cross_eq : cross = NoFourMUBs.{color_prefix}.cross := rfl\n\nprivate theorem label_count")
            stage=stage.replace("  apply no_two_six","  rw [orth_eq] at orthA orthB\n  rw [cross_eq] at crossAB\n  apply no_two_six")
            stage=stage.replace("(ordered_of_rows all_pairs)",f"NoFourMUBs.{prefix}.ordered_pairs")
            write_once(phy/"Stage.lean",stage)
    manifest.write_text(json.dumps(result,indent=2)+"\n")
    return result


if __name__ == "__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("numeric",type=Path)
    p.add_argument("output",type=Path)
    p.add_argument("--seed",type=int,required=True)
    p.add_argument("--trace-sha256",required=True)
    p.add_argument("--segments-per-file",type=int,default=4)
    p.add_argument("--color",action="store_true")
    p.add_argument("--cached",action="store_true",help="exact original row proof via a separately verified full label cache")
    a=p.parse_args()
    r=generate(a.numeric,a.output,a.seed,a.trace_sha256,a.segments_per_file,a.color,a.cached)
    print("Independent rows",len(r["rows"]),"of",r["label_count"],"complete:",r["complete"])
