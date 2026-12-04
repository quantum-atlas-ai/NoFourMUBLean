"""Replay the exact third-order target readout on the original 2346 Cap001 sphere."""

import argparse
from fractions import Fraction
from hashlib import sha256
from itertools import combinations_with_replacement, product
from pathlib import Path
import json
import re



SCALE = 2**32
BOUND = 13806
TERMS = list(combinations_with_replacement(range(4), 3))
COLUMNS = {term: [] for term in TERMS}
for i, column in enumerate(product(range(4), repeat=3)):
    COLUMNS[tuple(sorted(column))].append(i)


def matrix_rows(text, start, end, rows, cols):
    payload = text.split(start, 1)[1].split(end, 1)[0]
    result = [[int(value) for value in row.split(", ")]
              for row in re.findall(r"[!#]\[(-?\d[^\n\]]+)\]", payload)]
    if len(result) != rows or any(len(row) != cols for row in result):
        raise ValueError(f"Unexpected matrix shape for {start}")
    return result


def coefficients(repo):
    proof = repo / 'pursuits/mub6/formalization/joint/MUB6Joint/PilotBox'
    sources = repo / 'QatlibOpenQuestions/OpenQuestions/MUB6'
    source = proof / 'ProjectedCubic2346.lean'
    output = proof / 'Cap2346Output.lean'
    normal_basis = sources / 'SeedAtlasFrozenBasisData.lean'
    cap_data = sources / 'PolarAtlasBatch/Seed2346/CapChunk0000.lean'

    target = output.read_text()
    left = matrix_rows(target, 'def normalData : Matrix (Fin 4) (Fin 21) ℤ :=', '/--', 4, 21)
    phase_scale = int(re.search(r'^def phaseScale : ℤ := (\d+)$', target, re.M)[1])
    xscale = 36 * int(re.search(r'^def denominator : ℤ := (\d+)$', normal_basis.read_text(), re.M)[1])
    cap_literals = re.findall(r'⟨(-?\d+(?:, -?\d+){5})⟩', cap_data.read_text())
    normal_and_height = [int(x) for x in cap_literals[1].split(', ')]
    normal, height = normal_and_height[:4], Fraction(*normal_and_height[4:])
    if normal != [-241826720, 86670096, -590541934, 859179761] or height != Fraction(5934328539502025, 8388608):
        raise ValueError('The source cap differs from the released Cap001 input')

    exact = source.read_text()
    mid = matrix_rows(exact, 'private def midpointData', '/-- Rows', 21, 64)
    width = matrix_rows(exact, 'private def widthData', '/-- Rows', 21, 64)
    scales = list(map(int, re.findall(r'^def (?:scale|widthScale) : ℤ := (\d+)$', exact, re.M)))
    if len(scales) != 2 or scales[0] != scales[1]:
        raise ValueError('The cubic midpoint and radius must use the same integer denominator')
    den = phase_scale * xscale * scales[0]
    bounds = []
    full_mass = 0
    for row in left:
        centers = [sum(a*mid[i][j] for i,a in enumerate(row)) for j in range(64)]
        radii = [sum(abs(a)*width[i][j] for i,a in enumerate(row)) for j in range(64)]
        full_mass += sum((abs(a)+b)**2 for a,b in zip(centers,radii,strict=True))
        coeff = []
        for triple in TERMS:
            which = COLUMNS[triple]
            c = sum(centers[j] for j in which)
            r = sum(radii[j] for j in which)
            coeff.append(((c-r)*SCALE//den, -(-(c+r)*SCALE//den)))
        bounds.append(coeff)
    return bounds, normal, height, {
        'source_sha256': {str(p.relative_to(repo)):sha256(p.read_bytes()).hexdigest()
                          for p in (source, output, normal_basis, cap_data)},
        'full_cubic_matrix_frobenius_squared':str(Fraction(full_mass,den*den)),
    }


def multiply(first,second):
    corners = [x*y for x in first for y in second]
    return min(corners),max(corners)


def square(box):
    lo,hi=box
    extremities=(lo*lo,hi*hi)
    return (0 if lo<=0<=hi else min(extremities)),max(extremities)


def replay(repo):
    coeff,normal,height,bindings=coefficients(repo)
    stack=[(((-SCALE,SCALE),)*4,0)]
    tree=bytearray()
    depths=[0,0,0]
    while stack:
        box,depth=stack.pop()
        norm=[square(item) for item in box]
        if sum(lo for lo,_ in norm)>SCALE**2 or sum(hi for _,hi in norm)<SCALE**2:
            reason=0
        elif sum(max(n*lo,n*hi) for n,(lo,hi) in zip(normal,box,strict=True))*height.denominator < height.numerator*SCALE:
            reason=1
        else:
            monomials=[multiply(norm[i],box[k]) if i==j else
                       multiply(box[i],norm[j]) if j==k else
                       multiply(multiply(box[i],box[j]),box[k]) for i,j,k in TERMS]
            values=[]
            for row in coeff:
                ranges=[multiply(c,m) for c,m in zip(row,monomials,strict=True)]
                values.append((sum(lo for lo,_ in ranges),sum(hi for _,hi in ranges)))
            if sum(square(v)[1] for v in values)<=BOUND**2*SCALE**8:
                reason=2
            else:
                if depth>=44:
                    raise RuntimeError(f'Original cubic bound did not close at {box}')
                axis=max(range(4),key=lambda i:box[i][1]-box[i][0])
                lo,hi=box[axis]
                mid=(lo+hi)//2
                before,after=box[:axis],box[axis+1:]
                stack.append((before+((mid,hi),)+after,depth+1))
                stack.append((before+((lo,mid),)+after,depth+1))
                tree.append(3+axis)
                continue
        tree.append(reason)
        depths[reason]=max(depths[reason],depth)
    result = {
        'source':2346,'cap':1,'target':2711,'norm_limit':BOUND,'direction_scale':SCALE,
        'coefficient_intervals':coeff,'monomials':TERMS,'normal':normal,'height':str(height),
        'tree_nodes':len(tree),'leaf_counts':[tree.count(i) for i in range(3)],
        'leaf_max_depth':depths,'tree_sha256':sha256(tree).hexdigest(), **bindings,
    }
    return bytes(tree), result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--repo', type=Path, default=Path(__file__).resolve().parents[3])
    parser.add_argument('--tree', type=Path, help='write the exact binary subdivision if requested')
    args = parser.parse_args()
    tree, receipt = replay(args.repo)
    if args.tree is not None:
        args.tree.write_bytes(tree)
    print(json.dumps(receipt, indent=2))


if __name__ == '__main__':
    main()
