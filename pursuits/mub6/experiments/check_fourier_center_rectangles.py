"""Replay the completed center rectangles for the pinned Fourier side records."""

import argparse
from dataclasses import dataclass
from fractions import Fraction as Q
import gzip
from hashlib import sha256
import json
from pathlib import Path
import re

from atlas_affine_transfers import ARCHIVE_SHA, read_atlas, read_dyadic

TRACE_SCALE = 2**550
TRACE_ERROR = Q(1, 2**241)
CENTER_SCALE = 2**44
INPUT_WIDTH = Q(1, 2**36)
SHORT_SCALE = 2**84
GAUGE_ERROR = Q(1, 2**29)


@dataclass(frozen=True)
class Ball:
    center: Q
    radius: Q = Q(0)

    def __add__(self, other):
        return Ball(self.center + other.center, self.radius + other.radius)

    def __neg__(self):
        return Ball(-self.center, self.radius)

    def __sub__(self, other):
        return self + -other

    def __mul__(self, other):
        return Ball(self.center * other.center, abs(self.center) * other.radius +
                    abs(other.center) * self.radius + self.radius * other.radius)


@dataclass(frozen=True)
class Rectangle:
    re: Ball
    im: Ball

    def __add__(self, other):
        return Rectangle(self.re + other.re, self.im + other.im)

    def __neg__(self):
        return Rectangle(-self.re, -self.im)

    def __sub__(self, other):
        return self + -other

    def __mul__(self, other):
        return Rectangle(self.re * other.re - self.im * other.im,
                         self.re * other.im + self.im * other.re)

    def adjoint(self):
        return Rectangle(self.re, -self.im)

    def point(self):
        return rectangle(self.re.center, self.im.center)

    def rounded(self, width=Q(0)):
        return rectangle(Q(round(CENTER_SCALE*self.re.center), CENTER_SCALE),
                         Q(round(CENTER_SCALE*self.im.center), CENTER_SCALE), width)

    def size(self):
        return abs(self.re.center) + self.re.radius + abs(self.im.center) + self.im.radius

    def reciprocal_point(self):
        if self.re.radius or self.im.radius:
            raise ValueError("point reciprocal requires zero-width input")
        square = self.re.center**2 + self.im.center**2
        return rectangle(self.re.center / square, -self.im.center / square)

    def needed_width(self, point):
        return max(abs(a.center - b.center) + a.radius for a, b in
                   ((self.re, point.re), (self.im, point.im)))


def rectangle(re=Q(0), im=Q(0), width=Q(0)):
    return Rectangle(Ball(Q(re), width), Ball(Q(im), width))


ZERO, ONE = rectangle(), rectangle(1)


def matrix_mul(a, b):
    return [[sum((a[i][k] * b[k][j] for k in range(3)), ZERO) for j in range(3)]
            for i in range(3)]


def adjoint(a):
    return [[a[j][i].adjoint() for j in range(3)] for i in range(3)]


def matrix_sub(a, b):
    return [[x-y for x, y in zip(u, v, strict=True)] for u, v in zip(a, b, strict=True)]


def inverse_point(a):
    # Use the adjugate of the three-by-three rational point matrix.
    def minor(i, j):
        row = [n for n in range(3) if n != i]
        col = [n for n in range(3) if n != j]
        m, n = row
        k, l = col
        result = a[m][k] * a[n][l] - a[m][l] * a[n][k]
        return -result if (i+j) % 2 else result

    cofactors = [[minor(i, j) for j in range(3)] for i in range(3)]
    det = sum((a[0][j]*cofactors[0][j] for j in range(3)), ZERO)
    recip = det.reciprocal_point()
    return [[cofactors[j][i]*recip for j in range(3)] for i in range(3)]


def section(record, name):
    match = re.search(rf"^def {name} :[^\n]*\n.*?(?=^/--|^def |^end |\Z)", record, re.S | re.M)
    if not match:
        raise ValueError(f"missing source declaration {name}")
    return match[0]


def angles(record, name, count):
    line = section(record, name).splitlines()[0]
    values = [Q(int(a), int(b)) for a, b in re.findall(r"\((-?\d+)\s*/\s*(\d+)\)", line)]
    if len(values) != count:
        raise ValueError(f"{name} has {len(values)} entries, expected {count}")
    return values


def trace_boxes(record, table, radius, indices, expected):
    names = re.findall(r"\bangle(\d+)\b", section(record, table).splitlines()[0])
    if len(names) != 9 or len(indices) != len(expected):
        raise ValueError(f"unexpected source shape for {table}")
    boxes = []
    for i, angle in zip(indices, expected, strict=True):
        trace = section(record, "data" + names[i])
        value = re.search(r"^  angle := \((-?\d+)\s*/\s*(\d+)\)", trace, re.M)
        end = re.search(r"^  endpoint := ⟨(-?\d+), (-?\d+)⟩", trace, re.M)
        if value is None or end is None or Q(int(value[1]), int(value[2])) != -angle:
            raise ValueError(f"unbound entry {i} in {table}")
        boxes.append(rectangle(Q(int(end[1]), TRACE_SCALE), Q(-int(end[2]), TRACE_SCALE), radius))
    return boxes


def side(record, name):
    h = angles(record, name + "Center", 6)
    eps = int(re.search(r"^  epsDen := (\d+)", section(record, name), re.M)[1])
    trace = trace_boxes(record, name + "Side", TRACE_ERROR + Q(1, eps), range(6), h)
    return [[ONE]*3, trace[:3], trace[3:]], trace


def indicator(z):
    pos = z[0]*z[4] + z[1]*z[5] + z[2]*z[3]
    neg = z[0]*z[5] + z[1]*z[3] + z[2]*z[4]
    prod = ONE
    for a in z:
        prod = prod * a
    return ((pos+neg)*(pos-neg)*(pos-neg)*prod.adjoint()).im


def exact_tables(record):
    e = trace_boxes(record, "horizontalSeed", TRACE_ERROR, (1,2,4,5),
                    angles(record, "horizontalTheta", 4))
    e = [[ONE]*3, [ONE,*e[:2]], [ONE,*e[2:]]]
    b, hz = side(record, "horizontal")
    vt, vz = side(record, "vertical")
    c = [list(row) for row in zip(*vt, strict=True)]
    hsign, vsign = indicator(hz), indicator(vz)
    if hsign.center <= hsign.radius or vsign.center >= -vsign.radius:
        raise ValueError("a published orientation is not strict on its source side box")
    y0 = inverse_point(adjoint([[a.point() for a in row] for row in b]))
    zero = [[ZERO]*3 for _ in range(3)]
    identity = [[rectangle(i == j) for j in range(3)] for i in range(3)]
    e0, c0 = ([[x.point() for x in row] for row in a] for a in (e, c))
    d0 = matrix_sub(zero, matrix_mul(matrix_mul(c0, adjoint(e0)), y0))
    ebox, bbox, cbox = ([[x.rounded(INPUT_WIDTH) for x in row] for row in a] for a in (e,b,c))
    ybox, dbox = ([[x.rounded() for x in row] for row in a] for a in (y0,d0))
    needed = max(x.needed_width(y) for a, b in ((e,ebox), (b,bbox), (c,cbox))
                 for ar,br in zip(a,b,strict=True) for x,y in zip(ar,br,strict=True))
    residual = matrix_sub(matrix_sub(zero, matrix_mul(cbox, adjoint(ebox))), matrix_mul(dbox, adjoint(bbox)))
    defect = matrix_sub(identity, matrix_mul(adjoint(bbox), ybox))
    stats = {"input_width": needed,
             "residual": max(x.size() for row in residual for x in row),
             "inverse_size": max(x.size() for row in ybox for x in row),
             "inverse_defect": max(x.size() for row in defect for x in row)}
    ceilings = dict(input_width=INPUT_WIDTH, residual=Q(1, 2**28), inverse_size=Q(1), inverse_defect=Q(1,24))
    if any(stats[key] > ceilings[key] for key in stats):
        raise ValueError({key: str(stats[key]) for key in stats if stats[key] > ceilings[key]})
    joined = [a + b for a,b in zip(ebox,bbox,strict=True)] + [a + b for a,b in zip(cbox,dbox,strict=True)]
    tables = {label: [[int(getattr(a, channel).center*CENTER_SCALE) for a in row] for row in matrix]
              for label, channel, matrix in (("re","re",joined), ("im","im",joined),
                                              ("yr","re",ybox), ("yi","im",ybox))}
    return stats, tables


def short_trace(angle):
    """The exact short double-angle trace, including the sharper initial test."""
    reduced = angle / 2**16
    taylor = 1 - reduced**2/2, reduced - reduced**3/6
    first = tuple(round(x * SHORT_SCALE) for x in taylor)
    initial = abs(reduced)**4 * Q(5, 96), abs(reduced)**5 / 100
    if abs(reduced) > 1 or any(
        tail + abs(center - Q(point, SHORT_SCALE)) + Q(2, SHORT_SCALE) > Q(1, 2**61)
        for tail, center, point in zip(initial, taylor, first, strict=True)
    ):
        raise ValueError("the short trace needs a smaller initial argument")
    c, s = first
    for _ in range(16):
        if max(abs(c), abs(s)) > SHORT_SCALE:
            raise ValueError("short trace outside the certified component bounds")
        real, imag = c*c - s*s, 2*c*s
        c, s = (real + SHORT_SCALE//2)//SHORT_SCALE, (imag + SHORT_SCALE//2)//SHORT_SCALE
    coarse = [round(Q(coordinate * 65536, SHORT_SCALE)) for coordinate in (c, s)]
    return {"angle": str(angle), "first": list(first), "last": [c,s], "coarse": coarse}


def exact_gauge(phases, tables):
    if len(phases) != 36:
        raise ValueError("the atlas phase center must have 36 entries")
    p = [list(map(read_dyadic, phases[i:i+6])) for i in range(0,36,6)]
    dep = [[p[i][j] - p[i][0] - p[0][j] + p[0][0] for j in range(6)] for i in range(6)]
    mean = sum(map(sum, dep)) / 36
    row_mean = [sum(row) / 6 for row in dep]
    col_mean = [sum(col) / 6 for col in zip(*dep, strict=True)]
    traces = [[short_trace(-dep[i][j]) for j in range(6)] for i in range(6)]
    roundtrip = Q(0)
    chord = Q(0)
    for i in range(6):
        for j in range(6):
            roundtrip = max(roundtrip, abs(dep[i][j]-row_mean[i]-col_mean[j]+mean-p[i][j]))
            c, s = traces[i][j]["last"]
            real = abs(Q(tables["re"][i][j], CENTER_SCALE) - Q(c, SHORT_SCALE))
            imag = abs(Q(tables["im"][i][j], CENTER_SCALE) + Q(s, SHORT_SCALE))
            chord = max(chord, real + imag + 2*(Q(1, 2**26) + GAUGE_ERROR))
    if roundtrip > Q(1, 2**40) or chord > Q(1, 2**23):
        raise ValueError(f"phase lift budget exceeded: chord={chord}, roundtrip={roundtrip}")
    return {"chord": str(chord), "roundtrip": str(roundtrip), "traces": traces}


def summary(records):
    def worst(values):
        seed = max(values, key=lambda key: Q(values[key]))
        return {"seed": int(seed), "value": values[seed]}

    keys = ("input_width", "residual", "inverse_size", "inverse_defect")
    maxima = {name: worst({seed: item["box_checks"][name] for seed, item in records.items()})
              for name in keys}
    if all("gauge" in item for item in records.values()):
        maxima.update({name: worst({seed: item["gauge"][name] for seed, item in records.items()})
                       for name in ("chord", "roundtrip")})
    fingerprints = [{"seed": int(seed), "lean_sha256": item["lean_sha256"],
                      "witness_sha256": sha256(json.dumps(item, sort_keys=True,
                                                         separators=(",", ":")).encode()).hexdigest()}
                    for seed, item in records.items()]
    return {"maxima": maxima, "witnesses": fingerprints}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("records", type=Path)
    parser.add_argument("inventory", type=Path)
    parser.add_argument("--atlas", type=Path, help="also check the original quantitative phase lifts")
    parser.add_argument("--summary", action="store_true", help="record maxima and witness hashes")
    args = parser.parse_args()
    inventory_bytes = args.inventory.read_bytes()
    if inventory_bytes.startswith(b"\x1f\x8b"):
        manifest = json.loads(gzip.decompress(inventory_bytes))
        inventory = {str(seed): digest for seed, _, digest in manifest["records"]}
    else:
        inventory = {seed: item["lean_sha256"] for seed, item in json.loads(inventory_bytes).items()}
    if len(inventory) != 97:
        raise ValueError("expected the full original Fourier inventory")
    seeds = read_atlas(args.atlas)["seeds"] if args.atlas else None
    checked = {}
    for key, expected in inventory.items():
        source = args.records / f"Record{int(key):04}.lean"
        raw = source.read_bytes()
        digest = sha256(raw).hexdigest()
        if digest != expected:
            raise ValueError(f"the original source hash for seed {key} changed")
        try:
            stats, tables = exact_tables(raw.decode())
            item = {"lean_sha256": digest, "box_checks": {label: str(x) for label,x in stats.items()},
                    "tables": tables}
            if seeds is not None:
                item["gauge"] = exact_gauge(seeds[int(key)]["P"], tables)
        except ValueError as err:
            raise ValueError(f"seed {key}: {err}") from err
        checked[key] = item
    report = {"scope": "original Fourier records at their exact side boxes",
              "inventory_sha256": sha256(inventory_bytes).hexdigest(),
              "record_count": len(checked), "kernel_verified": False}
    if seeds is not None:
        report["atlas_sha256"] = ARCHIVE_SHA
    report.update(summary(checked) if args.summary else {"records": checked})
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
