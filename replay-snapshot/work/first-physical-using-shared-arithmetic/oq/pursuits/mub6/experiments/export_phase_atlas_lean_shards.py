"""Generate Lake modules for kernel-only, resumable proofs of concrete cap coverage.

The output directory is a disposable checkout's generated source directory.
Every shard proves coverage of its integer box. The result module checks box
equalities and reconstructs all halves and all eight faces in Lean.
"""

import argparse
import hashlib
import json
from pathlib import Path
import tarfile

from check_seed_atlas_cap_rows import ATLAS, EXPECTED_SHA256
from cover_seed_atlas_spheres import load_cert, read_caps
from export_phase_atlas_cap_tree import ARCHIVE, TREE_SHA256


PRELUDE = "QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasCapTree"
NS = "QatlibOpenQuestions.MUB6.SeedAtlas"
PACKAGE = "QatlibOpenQuestions.OpenQuestions.MUB6.PhaseAtlasBatch"


def half(box, axis, upper):
    lo, hi = box
    low, high = [2*x for x in lo], [2*x for x in hi]
    (low if upper else high)[axis] = lo[axis] + hi[axis]
    return (low, high)


def literal(box):
    vec = lambda xs: "![" + ",".join(map(str, xs)) + "]"
    return "⟨" + vec(box[0]) + ", " + vec(box[1]) + "⟩"


def assemble(axes, children, wrap):
    for axis in reversed(axes):
        children = [wrap(axis, l, r) for l, r in zip(children[::2], children[1::2])]
    return children[0]


def read_tree(it):
    code = 0
    for shift in (0, 7, 14, 21):
        b = next(it)
        code |= (b & 127) << shift
        if b < 128:
            break
    else:
        raise ValueError("invalid tree byte code")
    if code:
        return (1, code-1)
    children = [read_tree(it) for _ in range(8)]
    return (sum(n for n, _ in children), children)


def tree_term(tree, axes, ncaps):
    _, val = tree
    if isinstance(val, int):
        if not 0 <= val < ncaps:
            raise ValueError("invalid cap index")
        return f"(.leaf {val})"
    return assemble(axes, [tree_term(child, axes, ncaps) for child in val],
                    lambda a,l,r:f"(.split {a} {l} {r})")


def emit_file(path, imports, namespace, body):
    content = ("module\n\n" + "\n".join("public import " + i for i in imports) + "\n\n"
               + "@[expose] public section\nset_option maxRecDepth 100000\n"
               + "set_option maxHeartbeats 8000000\n\n"
               + "namespace " + namespace + "\nopen " + NS + "\n\n"
               + "\n\n".join(body) + "\n\nend " + namespace + "\n")
    path.write_text(content)


def emit_record(parent, key, caps, data, leaf_budget, module_budget):
    group = key.replace("seed-", "Seed").replace("edge-", "Edge")
    prefix = PACKAGE + "." + group
    namespace = NS + ".Generated." + group
    dest = parent / group
    dest.mkdir(exist_ok=False)
    rows = ["⟨" + ", ".join(map(str,[*c.normal,c.numerator,c.denominator])) + "⟩" for c in caps]
    emit_file(dest/"Data.lean", [PRELUDE], namespace,
              ["def caps : Array Cap :=\n  #[" + ",\n    ".join(rows) + "]"])
    parts = []
    body = []
    module_weight = 0
    shard_id = 0

    def finish_part():
        nonlocal body, module_weight
        if body:
            label = f"Part{len(parts):04d}"
            emit_file(dest/(label+".lean"), [prefix+".Data"], namespace, body)
            parts.append(prefix+"."+label)
            body = []
            module_weight = 0

    def emit_node(tree, axes, box):
        nonlocal shard_id, module_weight
        weight, children = tree
        if weight <= leaf_budget:
            if module_weight + weight > module_budget:
                finish_part()
            i = shard_id
            shard_id += 1
            module_weight += weight
            body.append(f"private def witness{i} : CapTree :=\n  {tree_term(tree, axes, len(caps))}")
            body.append(f"theorem shard{i} : BoxCovered caps {literal(box)} :=\n"
                        f"  (witness{i}).sound (by decide +kernel)")
            return f"(BoxCovered.of_same shard{i} (by decide +kernel))"
        boxes = [box]
        for axis in axes:
            boxes = [half(b, axis, v) for b in boxes for v in (False, True)]
        proofs = [emit_node(child, axes, b) for child,b in zip(children,boxes)]
        return assemble(axes, proofs, lambda a,l,r:f"(boxCovered_split {a} {l} {r})")

    it = iter(data)
    faces = []
    for axis in range(4):
        for pos in (False, True):
            lo, hi = [-1]*4, [1]*4
            lo[axis] = hi[axis] = 1 if pos else -1
            faces.append(emit_node(read_tree(it), [i for i in range(4) if i != axis], (lo,hi)))
    if next(it,None) is not None:
        raise ValueError("trailing bytes")
    finish_part()

    # Put each face in its own module so deep covers can be resumed face by face.
    facemods = []
    for idx, proof in enumerate(faces):
        node = f"Face{idx}"
        facemods.append(prefix+"."+node)
        text = f"theorem certifiedFace{idx} : BoxCovered caps (ZBox.face {idx//2} "
        text += ("true" if idx%2 else "false") + ") :=\n  " + proof
        emit_file(dest/(node+".lean"), parts, namespace, [text])
    cases = "\n".join("  · exact certifiedFace"+str(i) for i in range(8))
    theorem=("theorem sphereCovered : CoversSphere caps.toList := by\n"
             "  apply coversSphere_of_faces\n  intro i pos\n  fin_cases i <;> cases pos\n"
             +cases)
    emit_file(dest/"Result.lean", facemods+["Mathlib.Tactic.FinCases"], namespace,
              [theorem,"#print axioms sphereCovered"])
    return prefix+".Result"


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("output", type=Path)
    p.add_argument("--start", type=int, default=0)
    p.add_argument("--stop", type=int, default=2775)
    p.add_argument("--with-edge", action="store_true")
    p.add_argument("--leaves-per-proof", type=int, default=128)
    p.add_argument("--leaves-per-module", type=int, default=1024)
    args = p.parse_args()
    if not 0 <= args.start <= args.stop <= 2775 or not 1 <= args.leaves_per_proof <= args.leaves_per_module:
        p.error("invalid range or proof/module sizes")
    selected={f"seed-{i:04d}" for i in range(args.start,args.stop)}
    if args.with_edge:
        selected.add("edge-0000")
    if not selected:
        p.error("no records selected")
    args.output.mkdir(parents=True,exist_ok=True)
    if hashlib.sha256(ARCHIVE.read_bytes()).hexdigest() != TREE_SHA256:
        raise ValueError("unexpected certificate archive")
    atlas=load_cert(ATLAS)
    with tarfile.open(ARCHIVE,mode="r|gz") as tar:
        it=iter(tar)
        first=next(it)
        if first.name!="manifest.json":
            raise ValueError("manifest is missing")
        manifest=json.load(tar.extractfile(first))
        if manifest["atlas_sha256"]!=EXPECTED_SHA256:
            raise ValueError("manifest atlas mismatch")
        receipts={r["record"]:r for r in manifest["records"]}
        for f in it:
            k=f.name.removesuffix(".c2")
            if k not in selected:
                continue
            data=tar.extractfile(f).read()
            if hashlib.sha256(data).hexdigest()!=receipts[k]["tree_sha256"]:
                raise ValueError(f"{k}: tree hash mismatch")
            kind,i=k.split("-")
            record=atlas["seeds" if kind=="seed" else "edge"][int(i)]
            print(emit_record(args.output,k,read_caps(record),data,
                              args.leaves_per_proof,args.leaves_per_module),flush=True)
            selected.remove(k)
        if selected: raise ValueError(f"records absent from archive: {sorted(selected)}")


if __name__=="__main__":
    main()
