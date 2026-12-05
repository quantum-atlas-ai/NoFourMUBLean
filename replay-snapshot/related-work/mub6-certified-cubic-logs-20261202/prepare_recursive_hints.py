from pathlib import Path
import sys
s=Path(sys.argv[1]).read_text()
s=s.replace('def rewrite(cd, slab, stored, refined, labels, g):','def rewrite(cd, slab, stored, refined, labels, g, subdivisions=None):')
s=s.replace('            for children in itertools.product(*[(n[2], n[3]) for n in nodes]):\n                visit(depth - 1, children)\n            return','''            child_cuts = [pos]
            for children in itertools.product(*[(n[2], n[3]) for n in nodes]):
                visit(depth - 1, children)
                child_cuts.append(pos)
            if subdivisions is not None and pos-cursor > 256:
                subdivisions[depth,cursor,pos] = child_cuts
            return''')
s=s.replace('def lean_slab_parts(a, b, hints, cuts):','def lean_slab_parts(a, b, hints, cuts, subdivisions=None):')
key='    boundaries = set()\n'
replacement='''    boundaries = set()

    def split_inside(first, last):
        return subdivisions is not None and last-first >= 1536

    def inner_cuts(depth, first, last):
        boundaries.update((first,last))
        if depth == 0 or last-first <= 256:
            return
        children = subdivisions[depth,first,last]
        if len(children) != 33 or children[0] != first+1 or children[-1] != last or children != sorted(children):
            raise ValueError("bad binary subtree hint boundaries")
        for lo,hi in zip(children,children[1:]):
            inner_cuts(depth-1,lo,hi)

    if any(split_inside(lo,hi) for lo,hi in zip(cuts,cuts[1:])):
        lines.extend([
            "private theorem descend {d : ℕ} {v : V12} {a b c e f : CT} {hs out : List ℕ}",
            "    (direct : rejectB cfg (cfg.lv (d+1)) v = false)",
            "    (tang : tang2B cfg t2cfg (d+1) (hd hs) v (rowv cfg.W0 a b c e f) = false)",
            "    (rest : kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted d) a b c e f (tl hs) = some out) :",
            "    binL cfg t2cfg MUB6Joint.HintOwners.hinted (d+1) v a b c e f hs = some out := by",
            "  change stepH cfg t2cfg d _ v a b c e f hs = some out",
            "  simpa only [stepH,direct,tang,Bool.cond_false] using rest", "",
        ])
'''
assert s.count(key)==1;s=s.replace(key,replacement)
s=s.replace('            boundaries.update((first, last))\n            return','''            boundaries.update((first, last))
            if n == 3 and split_inside(first,last):
                inner_cuts(3,first,last)
            return''')
key='    def emit(path, start, cells):'
new='''    def inner(tag, depth, nodes, first, last):
        acc = "cfg.W0"
        for v in nodes:
            acc = f"({acc}.add {v}.v)"
        run = f"binL cfg t2cfg MUB6Joint.HintOwners.hinted {depth} {acc} " + " ".join(nodes)
        stmt = f"private theorem ok_{tag} : {run} suffix{first} = some suffix{last} := by"
        if depth == 0 or last-first <= 256:
            lines.extend([stmt+" decide +kernel", ""])
            return
        children = subdivisions[depth,first,last]
        names = []
        for j,bits in enumerate(itertools.product(("l","r"),repeat=5)):
            name = f"{tag}_b{j}"
            names.append("ok_"+name)
            inner(name, depth-1, [v+"."+b for v,b in zip(nodes,bits)], children[j], children[j+1])
        lines.extend([stmt, "  apply descend", "  · decide +kernel", "  · decide +kernel",
            f"  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted {depth-1}) " +
            " ".join(nodes) + f" suffix{first+1} = some suffix{last}",
            "    simp only [kidsH,h2H,h3H,h4H,h5H,Option.bind_some,"+",".join(names)+"]", ""])

'''+key
assert s.count(key)==1;s=s.replace(key,new)
key='        if n and (last - first <= 256 or n == 3):\n            lines.extend('
new='''        if n == 3 and split_inside(first,last):
            nodes = [f"T1_{a}",f"T2_{b}"]+[f"T{i+3}_{v}" for i,v in enumerate(path)]
            inner(tag,3,nodes,first,last)
            return tag
'''+key;assert s.count(key)==1;s=s.replace(key,new)
assert 'stream, counts, cuts = rewrite' in s
s=s.replace('        stream, counts, cuts = rewrite(cd, (a, b), stored, index, labels, g)','        subdivisions = {}\n        stream, counts, cuts = rewrite(cd, (a, b), stored, index, labels, g, subdivisions)')
s=s.replace('lean_slab_parts(a, b, stream, cuts) if','lean_slab_parts(a, b, stream, cuts, subdivisions) if')
Path(sys.argv[2]).write_text(s)
