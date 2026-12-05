"""Reuse each verified child at the precise boundary of the original 32-way traversal."""
from pathlib import Path
import argparse
import re

ORDER = ["kidsH", "h2H", "h3H", "h4H", "h5H"]
SIMPLIFY = "    simp only [kidsH,h2H,h3H,h4H,h5H,Option.bind_some,"

def compose(names, ranges, depth=0):
    if len(names) == 1:
        return ["exact " + names[0]]
    half = len(names) // 2
    middle = ranges[names[half]][0]
    lines = ["unfold " + ORDER[depth],
             "apply MUB6Joint.HintSteps.bind_some (mid := suffix" + middle + ")"]
    for part in [names[:half], names[half:]]:
        head, *tail = compose(part, ranges, depth+1)
        lines.append("· " + head)
        lines.extend("  " + s for s in tail)
    return lines

def transform(source):
    if SIMPLIFY not in source:
        return source
    ranges = {n: (start, end) for n, start, end in re.findall(
        r"^private theorem (ok_\w+) : binL [^\n]+? suffix(\d+) = some suffix(\d+) :=", source, re.M)}
    old = re.search(r"^private theorem descend .*?^  simpa only \[stepH,direct,tang,Bool.cond_false\] using rest\n\n", source, re.M|re.S)
    if old is None:
        raise ValueError("missing original descent proof")
    source=source[:old.start()]+source[old.end():]
    source="import MUB6Joint.HintSteps\n"+source.replace("  apply descend\n","  apply MUB6Joint.HintSteps.descend\n")
    result=[]
    for line in source.splitlines():
        if not line.startswith(SIMPLIFY):
            result.append(line)
            continue
        names=line[len(SIMPLIFY):-1].split(",")
        if len(names)!=32 or not line.endswith("]") or any(
                ranges[n][1] != ranges[m][0] for n,m in zip(names,names[1:])):
            raise ValueError("children do not form the original consecutive hint stream")
        if [n.rsplit("_b",1)[-1] for n in names] != list(map(str,range(32))):
            raise ValueError("child addresses out of source order")
        result.extend("    "+row for row in compose(names,ranges))
    return "\n".join(result)+"\n"

if __name__ == "__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source",type=Path)
    parser.add_argument("output",type=Path)
    args=parser.parse_args()
    args.output.write_text(transform(args.source.read_text()))
