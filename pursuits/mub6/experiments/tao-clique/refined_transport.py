"""Rebuild and independently check every actual candidate of the Tao 24/48/96 refinements."""

import argparse
import gzip
import hashlib
import json
import struct
from collections import Counter
from dataclasses import dataclass
from pathlib import Path

import numpy as np
from integer_sieve import EXPONENTS, blocks, phase_table, sift
from m12_transport import (
    DEFAULT_PROFILES,
    PERMS,
    PROFILES_SHA,
    RETAINED_SHA,
    array_sha,
    code,
    digits,
    read,
)

DEFAULT_M12 = DEFAULT_PROFILES.with_name("tao-m12-original-transport.bin.gz")
SOURCE_GRAPH = Path(__file__).with_name("graph.json")
GRAPH_SHA = "9d6f10ed7505a4b716f86837196aab064a3a40f1f13482f4c81c5b6e195dc627"
LEVELS = (24, 48, 96)
RAW_DIGESTS = {
    24: "0734d3de9159a04678875d34351430706ecce2ee0e69cc1d2a22b36063806e1b",
    48: "1257a91ea031f708817042cda1baa3e7d91ab9a35b09d30da471e4ee32a58e3b",
    96: "a03e3dcae8f3fa965119e5eecea4653a2feae74ee407503879bd88211895ae1b",
}
HEADER = struct.Struct("<8sIIIII")
MAGIC = b"TAOCHLD1"
PERM_ARRAY = np.array(PERMS, dtype=np.int64)
BITS5 = np.array([2**i for i in reversed(range(5))], dtype=np.int64)
PERM_POWERS = np.array([5**i for i in reversed(range(5))], dtype=np.int64)
PERM_IDS = np.full(5**5, -1, dtype=np.int64)
PERM_IDS[PERM_ARRAY @ PERM_POWERS] = np.arange(len(PERMS))


def powers(m):
    return np.array([m**i for i in reversed(range(5))], dtype=np.int64)


def unpack_ids(ids, m):
    return np.asarray(ids, dtype=np.int64)[:, None] // powers(m)[None, :] % m


def fixed_sources():
    gp = SOURCE_GRAPH.read_bytes()
    pr = DEFAULT_PROFILES.read_bytes()
    if (
        hashlib.sha256(gp).hexdigest() != GRAPH_SHA
        or hashlib.sha256(pr).hexdigest() != PROFILES_SHA
    ):
        raise ValueError("changed public graph or template archive")
    return (
        {v["M"]: v for v in json.loads(gp)["levels"]},
        {v["M"]: v for v in json.loads(gzip.decompress(pr))},
    )


@dataclass
class RefinedLevel:
    m: int
    parents: np.ndarray
    retained: np.ndarray
    entries: np.ndarray
    profiles: int

    def raw(self):
        return (
            HEADER.pack(
                MAGIC,
                self.m,
                len(self.parents),
                len(self.retained),
                len(self.entries),
                self.profiles,
            )
            + self.parents.astype("<u8").tobytes()
            + self.retained.astype("<u8").tobytes()
            + self.entries.astype("<u4").tobytes()
        )

    @classmethod
    def decode(cls, raw):
        magic, m, p, k, n, profiles = HEADER.unpack_from(raw)
        if (
            magic != MAGIC
            or m not in LEVELS
            or n != 32 * p
            or len(raw) != HEADER.size + 8 * (p + k) + 4 * n
        ):
            raise ValueError("malformed refined transport dimensions")
        if hashlib.sha256(raw).hexdigest() != RAW_DIGESTS[m]:
            raise ValueError("archive differs from the fixed full source transport")
        parents = np.frombuffer(raw, dtype="<u8", count=p, offset=HEADER.size)
        retained = np.frombuffer(raw, dtype="<u8", count=k, offset=HEADER.size + 8 * p)
        entries = np.frombuffer(
            raw, dtype="<u4", count=n, offset=HEADER.size + 8 * (p + k)
        )
        return cls(m, parents, retained, entries, profiles)

    def source_rows(self, indices):
        """Invert the published parent-major child enumeration independently of the sieve callback."""
        pos = np.asarray(indices, dtype=np.int64)
        if not ((0 <= pos) & (pos < len(self.entries))).all():
            raise ValueError("source position out of bounds")
        return (
            2 * unpack_ids(self.parents[pos // 32], self.m // 2)
            + (pos[:, None] // BITS5[None, :]) % 2
        )


def replay_level(parents, m, table, public, profiles):
    pids = parents @ powers(m // 2)
    sorted_slots = np.argsort(pids)
    sorted_ids = pids[sorted_slots]
    if len(set(map(int, pids))) != len(pids):
        raise ValueError("duplicate original source parent")
    profile_codes = np.array([r[0] for r in profiles], dtype=np.int64)
    if not (profile_codes[1:] > profile_codes[:-1]).all():
        raise ValueError("unexpected profile ordering")
    data = np.zeros(32 * len(parents), dtype=np.uint32)

    def positions(rows):
        raw_parent = (rows // 2) @ powers(m // 2)
        rank = np.searchsorted(sorted_ids, raw_parent)
        if not (sorted_ids[rank] == raw_parent).all():
            raise ValueError("source parent absent")
        return 32 * sorted_slots[rank] + (rows % 2) @ BITS5

    def reject(level, col, rows):
        if level != m:
            raise ValueError("wrong refinement level")
        translated = (rows - (m // 3) * EXPONENTS[:, col]) % m
        direct_order = np.argsort(translated, axis=1, kind="stable")
        direct = np.take_along_axis(translated, direct_order, axis=1)
        conjugate = m - 1 - direct[:, ::-1]
        a, b = direct @ powers(m), conjugate @ powers(m)
        neg = b < a
        target = np.minimum(a, b)
        pridx = np.searchsorted(profile_codes, target)
        if not (profile_codes[pridx] == target).all():
            raise ValueError("missing genuine rejection template")
        perm = np.where(neg[:, None], direct_order[:, ::-1], direct_order)
        pindex = PERM_IDS[perm @ PERM_POWERS]
        if np.any(pindex < 0):
            raise ValueError("invalid coordinate permutation")
        lhs = (
            3 * (2 * np.take_along_axis(rows, perm, axis=1) + 1)
            - 2 * m * EXPONENTS[:, col][perm]
        )
        d = np.where(neg[:, None], conjugate, direct)
        rhs = (1 - 2 * neg.astype(np.int64))[:, None] * 3 * (2 * d + 1)
        if np.any((lhs - rhs) % (6 * m)):
            raise ValueError("invalid exact integer winding")
        pos = positions(rows)
        if np.any(data[pos]):
            raise ValueError("source candidate received two certificates")
        data[pos] = (
            2
            | (col << 2)
            | (pridx << 5)
            | (pindex << 19)
            | (neg.astype(np.int64) << 26)
        )

    ax, ay = np.asarray(table, dtype=np.int64).T
    kept = []
    for group in blocks(parents, m):
        survivors, _, _ = sift(group, m, ax, ay, {}, on_rejections=reject)
        kept.append(survivors)
    survivors = np.concatenate(kept)
    keep_slots = positions(survivors)
    if np.any(data[keep_slots]):
        raise ValueError("published survivor also rejected")
    data[keep_slots] = 1 | (np.arange(len(survivors), dtype=np.uint32) << 2)
    if (
        not data.all()
        or len(survivors) != public["kept"]
        or len(data) != public["tested"]
        or array_sha(survivors) != public["sha256"]
    ):
        raise ValueError("source enumeration differs from the published retained array")
    return RefinedLevel(m, pids, survivors @ powers(m), data, len(profiles)), survivors


def verify(data, parent_public, public, profiles, chunksize=8192):
    """Second pass: decode every persisted word without sorting or reusing the producer's permutation search."""
    if (
        data.profiles != len(profiles)
        or len(data.entries) != public["tested"]
        or len(data.retained) != public["kept"]
    ):
        raise ValueError("unexpected actual input counts")
    if array_sha(unpack_ids(data.parents, data.m // 2)) != parent_public["sha256"]:
        raise ValueError("original parent array digest mismatch")
    if array_sha(unpack_ids(data.retained, data.m)) != public["sha256"]:
        raise ValueError("original retained array digest mismatch")
    source_ids = set()
    used_slots = np.zeros(len(data.retained), dtype=np.uint32)
    codes = np.array([r[0] for r in profiles], dtype=np.int64)
    by_col = Counter()
    used_profiles = set()
    conjugated = 0
    wind_totals = Counter()
    # Encode candidate IDs as uint64 before hashing. At M=96 some exceed uint32.
    source_hash = hashlib.sha256()
    for j in range(0, len(data.entries), chunksize):
        pos = np.arange(j, min(j + chunksize, len(data.entries)), dtype=np.int64)
        rows = data.source_rows(pos)
        ids = rows @ powers(data.m)
        source_hash.update(ids.astype("<u8").tobytes())
        source_ids.update(map(int, ids))
        tokens = data.entries[pos].astype(np.int64)
        keep = tokens % 4 == 1
        reject = tokens % 4 == 2
        if not np.all(keep | reject):
            raise ValueError("missing candidate classification")
        if np.any(keep):
            ix = tokens[keep] >> 2
            if np.any(ix >= len(data.retained)) or not np.all(
                data.retained[ix] == ids[keep]
            ):
                raise ValueError("wrong original retained slot")
            np.add.at(used_slots, ix, 1)
        t = tokens[reject]
        raw = rows[reject]
        col = (t >> 2) & 7
        idx = (t >> 5) & 16383
        pid = (t >> 19) & 127
        neg = t >> 26
        if (
            np.any(col >= 6)
            or np.any(idx >= len(profiles))
            or np.any(pid >= 120)
            or np.any(neg > 1)
        ):
            raise ValueError("noncanonical certificate encoding")
        p = PERM_ARRAY[pid]
        dx = unpack_ids(codes[idx], data.m)
        exponent = EXPONENTS[p, col[:, None]]
        lhs = 3 * (2 * np.take_along_axis(raw, p, axis=1) + 1) - 2 * data.m * exponent
        rhs = (1 - 2 * neg)[:, None] * 3 * (2 * dx + 1)
        winds, rem = np.divmod(lhs - rhs, 6 * data.m)
        if np.any(rem) or np.any((winds < -1) | (winds > 1)):
            raise ValueError("five integer Matches failed")
        by_col.update(
            dict(
                zip(
                    *[v.tolist() for v in np.unique(col, return_counts=True)],
                    strict=True,
                )
            )
        )
        wind_totals.update(
            dict(
                zip(
                    *[v.tolist() for v in np.unique(winds, return_counts=True)],
                    strict=True,
                )
            )
        )
        used_profiles.update(map(int, np.unique(idx)))
        conjugated += int(neg.sum())
    if (
        len(source_ids) != len(data.entries)
        or not np.all(used_slots == 1)
        or len(used_profiles) != len(profiles)
    ):
        raise ValueError(
            "duplicate original ID, unused retained slot, or missing template"
        )
    return {
        "M": data.m,
        "parents": len(data.parents),
        "tested": len(data.entries),
        "rejected": len(data.entries) - len(data.retained),
        "kept": len(data.retained),
        "templates": len(used_profiles),
        "conjugated": conjugated,
        "parent_order_sha256": parent_public["sha256"],
        "retained_order_sha256": public["sha256"],
        "candidate_ids_u64le_sha256": source_hash.hexdigest(),
        "per_column": [by_col[i] for i in range(6)],
        "per_coordinate_windings": {str(k): v for k, v in sorted(wind_totals.items())},
    }


def lookup(data, profiles, position):
    row = tuple(map(int, data.source_rows([position])[0]))
    t = int(data.entries[position])
    out = {
        "M": data.m,
        "position": position,
        "parent_slot": position // 32,
        "child": position % 32,
        "digits": row,
        "raw_id": code(row, data.m),
    }
    if t % 4 == 1:
        return {**out, "kind": "retained", "published_slot": t >> 2}
    col = (t >> 2) & 7
    idx = (t >> 5) & 16383
    perm = PERMS[(t >> 19) & 127]
    neg = bool(t >> 26)
    target = digits(profiles[idx][0], data.m)
    wind = []
    for i, j in enumerate(perm):
        v, r = divmod(
            3 * (2 * row[j] + 1)
            - 2 * data.m * int(EXPONENTS[j, col])
            - (1 - 2 * int(neg)) * 3 * (2 * target[i] + 1),
            6 * data.m,
        )
        if r:
            raise ValueError("decoded sample does not match")
        wind.append(v)
    return {
        **out,
        "kind": "rejected",
        "column": col,
        "template": idx,
        "permutation": perm,
        "conjugate": neg,
        "winding": wind,
    }


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    sub = cli.add_subparsers(dest="mode", required=True)
    a = sub.add_parser("replay")
    a.add_argument("output", type=Path)
    a = sub.add_parser("check")
    a.add_argument("directory", type=Path)
    a = sub.add_parser("lookup")
    a.add_argument("directory", type=Path)
    a.add_argument("level", type=int, choices=LEVELS)
    a.add_argument("position", type=int)
    args = cli.parse_args()
    public, profile_map = fixed_sources()
    receipt_name = "refined-transport.json"
    if args.mode == "replay":
        args.output.mkdir(parents=True, exist_ok=True)
        p = read(DEFAULT_M12)
        parents = unpack_ids(p.retained, 12)
        if array_sha(parents) != RETAINED_SHA:
            raise ValueError("changed M=12 starting list")
        phases, _ = phase_table()
        receipts = []
        for m in LEVELS:
            profiles = profile_map[m]["profiles"]
            data, parents = replay_level(parents, m, phases, public[m], profiles)
            raw = data.raw()
            reloaded = RefinedLevel.decode(raw)
            record = verify(reloaded, public[m // 2], public[m], profiles)
            name = f"m{m}-original-transport.bin.gz"
            compressed = gzip.compress(raw, mtime=0)
            (args.output / name).write_bytes(compressed)
            record.update(
                filename=name,
                raw_sha256=hashlib.sha256(raw).hexdigest(),
                gzip_sha256=hashlib.sha256(compressed).hexdigest(),
                compressed_bytes=len(compressed),
            )
            receipts.append(record)
            print(json.dumps(record), flush=True)
        (args.output / receipt_name).write_text(json.dumps(receipts, indent=2) + "\n")
    else:
        receipts = json.loads((args.directory / receipt_name).read_bytes())
        for rec in receipts:
            m = rec["M"]
            if args.mode == "lookup" and args.level != m:
                continue
            packed = (args.directory / rec["filename"]).read_bytes()
            raw = gzip.decompress(packed)
            if (
                hashlib.sha256(raw).hexdigest() != rec["raw_sha256"]
                or hashlib.sha256(packed).hexdigest() != rec["gzip_sha256"]
            ):
                raise ValueError("changed archive size or digest")
            data = RefinedLevel.decode(raw)
            profiles = profile_map[m]["profiles"]
            if args.mode == "lookup":
                print(json.dumps(lookup(data, profiles, args.position)))
                return
            report = verify(data, public[m // 2], public[m], profiles)
            if any(rec[k] != v for k, v in report.items()):
                raise ValueError("archived receipt disagrees with full replay")
            print(
                f"M={m} verified {len(data.entries)} original candidates and all five integer coordinates per reject"
            )


if __name__ == "__main__":
    main()
