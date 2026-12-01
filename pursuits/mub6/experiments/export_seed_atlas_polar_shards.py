"""Generate independently buildable kernel checks of source polar vertices and their final theorem."""

import argparse
from pathlib import Path

from check_seed_atlas_cap_rows import ATLAS
from check_seed_atlas_polar_neighbors import certify
from cover_seed_atlas_spheres import load_cert, read_caps

BASE = "QatlibOpenQuestions.OpenQuestions.MUB6"
NAMESPACE = "QatlibOpenQuestions.MUB6.SeedAtlas.Polar"


def ids(values):
    return "![" + ", ".join(map(str, values)) + "]"


def lookup(values, index, offset=0):
    """Balanced ordered dispatch; valid indices select the corresponding literal."""
    if len(values) == 1:
        return values[0]
    cut = len(values)//2
    left = lookup(values[:cut], index, offset)
    right = lookup(values[cut:], index, offset+cut)
    return f"(if {index} < {offset+cut} then {left} else {right})"


def lean_file(path, imports, ns, declarations):
    path.write_text("module\n\n" + "\n".join("public import " + s for s in imports)
                    + "\n\n@[expose] public section\nset_option maxHeartbeats 8000000\n"
                      "set_option maxRecDepth 100000\n\nnamespace " + ns + "\nopen "
                    + NAMESPACE + "\n\n" + "\n\n".join(declarations) + "\n\nend " + ns + "\n")


def definition_chunks(dest, mod, ns, tag, typ, values, chunk_size):
    mods, bounds, calls = [], [], []
    for a in range(0,len(values),chunk_size):
        label = f"{tag}Chunk{a//chunk_size:04d}"
        b = min(len(values),a+chunk_size)
        term = lookup(values[a:b],"i",a)
        lean_file(dest/(label+".lean"), [BASE+".SeedAtlasPolarCover"], ns,
                  [f"def {label} (i : ℕ) : {typ} :=\n  {term}"])
        mods.append(mod+"."+label)
        bounds.append(a)
        calls.append(f"({label} i.val)")
    def combine(a,b):
        if a+1 == b:
            return calls[a]
        mid=(a+b)//2
        return f"(if i.val < {bounds[mid]} then {combine(a,mid)} else {combine(mid,b)})"
    return mods,combine(0,len(calls))


def combine_proofs(proofs):
    if len(proofs)==1: return proofs[0]
    mid=len(proofs)//2
    return f"(PassesWindow.join {combine_proofs(proofs[:mid])} {combine_proofs(proofs[mid:])})"


def emit(parent, kind, i, original, data_chunk, window_size, proof_chunk):
    caps = read_caps(original)
    rows = certify(original,export=True)
    m,n=len(caps),len(rows["integer_vertices"])
    key=kind.capitalize()+f"{i:04d}"
    mod=BASE+".PolarAtlasBatch."+key
    namespace=NAMESPACE+".Generated."+key
    dest=parent/key
    dest.mkdir(parents=True,exist_ok=False)
    cap_lits=["⟨"+", ".join(map(str,[*c.normal,c.numerator,c.denominator]))+"⟩" for c in caps]
    entry_lits=["⟨⟨"+", ".join(map(str,p))+"⟩, "+ids(act)+", "+ids(nxt)+"⟩"
                for p,act,nxt in zip(rows["integer_vertices"],rows["active_caps"],rows["neighbors"])]
    caps_mods,cap_table=definition_chunks(dest,mod,namespace,"Cap","Cap",cap_lits,data_chunk)
    v_mods,entry_table=definition_chunks(dest,mod,namespace,"Vertex",f"Vertex {n} {m}",entry_lits,data_chunk)
    lean_file(dest/"Tables.lean",caps_mods+v_mods,namespace,
              [f"def caps (i : Fin {m}) : Cap :=\n  {cap_table}",
               f"def entries (i : Fin {n}) : Vertex {n} {m} :=\n  {entry_table}"])
    proof_mods,joins=[],[]
    for a in range(0,n,proof_chunk*window_size):
        b=min(n,a+proof_chunk*window_size)
        body=[]
        names=[]
        for j in range(a,b,window_size):
            width=min(b-j,window_size)
            label=f"window{j}"
            names.append(label)
            body.append(f"private theorem {label} : PassesWindow (rowNatTest caps entries) {j} {width} := "
                        "by decide +kernel")
        group=f"group{a}"
        body.append(f"theorem {group} : PassesWindow (rowNatTest caps entries) {a} {b-a} :=\n  "
                    +combine_proofs(names))
        joins.append(group)
        file=f"Proof{a//(proof_chunk*window_size):04d}"
        lean_file(dest/(file+".lean"),[mod+".Tables"],namespace,body)
        proof_mods.append(mod+"."+file)
    result = f"""theorem sphereCovered {{r : ℝ}} (hr : 0 < r) {{w : Fin 4 → ℝ}}
    (hw : Real.sqrt (∑ j, w j ^ 2) = r) : ∃ j : Fin {m}, (caps j).Hits r w :=
  hits_of_window caps entries {combine_proofs(joins)} hr hw"""
    lean_file(dest/"Result.lean",proof_mods,namespace,[result,"#print axioms sphereCovered"])
    return mod+".Result"


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("output",type=Path)
    p.add_argument("--start",type=int,default=0)
    p.add_argument("--stop",type=int,default=2775)
    p.add_argument("--with-edge",action="store_true")
    p.add_argument("--rows-per-data-module",type=int,default=128)
    p.add_argument("--rows-per-proof",type=int,default=8)
    p.add_argument("--proofs-per-module",type=int,default=16)
    args=p.parse_args()
    if not 0<=args.start<=args.stop<=2775 or args.start==args.stop and not args.with_edge:
        p.error("invalid or empty range")
    if min(args.rows_per_data_module,args.rows_per_proof,args.proofs_per_module)<1:
        p.error("all shard sizes must be positive")
    source=load_cert(ATLAS)
    items=[("seed",i,source["seeds"][i]) for i in range(args.start,args.stop)]
    if args.with_edge:items.append(("edge",0,source["edge"][0]))
    for kind,i,record in items:
        print(emit(args.output,kind,i,record,args.rows_per_data_module,args.rows_per_proof,args.proofs_per_module),
              flush=True)
