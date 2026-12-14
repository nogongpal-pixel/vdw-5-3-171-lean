"""Reconstruct all three formulas independently and compare canonical DIMACS."""
from hashlib import sha256
from itertools import product
from pathlib import Path
import re
import sys

SOURCE_PIN = "74d93fa851d9033830c5c1c658cb423589582617404548377c3acb1a212ce33e"
FIRST = (57, 58, 63, 66, 71, 72, 89, 93, 96, 104, 109, 113, 118, 131, 138)
SIZES = {"base": (6857, 51917), "cuts": (6857, 76336), "exchange": (58140, 119937)}


def ensure(ok, detail):
    if not ok:
        raise ValueError(detail)


def inputs(root):
    source = (root / "MathProof/W53Compact.lean").read_bytes().replace(b"\r\n", b"\n")
    ensure(sha256(source).hexdigest() == SOURCE_PIN, "unexpected source")
    text = source.decode("utf-8")
    section = text.split("def values : List Nat := [")[1].split("]")[0]
    weights = list(map(int, re.findall(r"\d+", section)))
    chunks = text.split("def masks :")[0]
    masks = [int(x, 16) for x in re.findall(r"0x[0-9a-f]{43}", chunks)]
    ensure(len(weights) == 171 and sum(weights) == 30000 and min(weights) > 0, "weights")
    ensure(len(masks) == len(set(masks)) == 728 and max(masks) < 2**171, "masks")
    return weights, masks


def base(weights, masks):
    for d in range(1, 86):
        for i in range(171 - 2*d):
            yield [-1 - 40*j for j in (i, i+d, i+2*d)]
    for m in masks:
        yield [(-1 if m >> i & 1 else 1) * (40*i+1) for i in range(171)]
    for i, w in enumerate(weights):
        yield [-40*i - 18]
        for b in range(16):
            total = 40*i + 2 + b
            for x, y, z in product((0, 1), repeat=3):
                s = x*((w >> b) & 1) + y + z
                guard = [(1-2*v)*t for v, t in ((x, 40*i+1), (y, total+40), (z, total+16))]
                yield guard + [total if s % 2 else -total]
                yield guard + [total+17 if s >= 2 else -total-17]
    for j in range(16):
        yield [(6842+j)*(1 if 26787 >> j & 1 else -1)]
    yield [17]


def cuts(weights, masks):
    yield from base(weights, masks)
    yield [-1 - 40*i for i in FIRST]
    for m in masks:
        chosen = [i for i in range(171) if m >> i & 1]
        for k in chosen:
            yield [-1 - 40*i for i in chosen if i != k]


def site(i):
    return 80*i + 1


def edge(i, j):
    return 2*(171*i+j) + 2


def exchange(weights, masks):
    for clause in cuts(weights, masks):
        yield [(1 if t > 0 else -1)*(2*abs(t)-1) for t in clause]
    for b in range(171):
        for a in range(b):
            yield [-edge(a, b), site(a)]
            yield [-edge(a, b), site(b)]
    # Recover partners from the original triples in their generation order.
    pairs = [[] for _ in range(171)]
    for d in range(1, 86):
        for i in range(171):
            matches = []
            for start in (i, i-d, i-2*d):
                if 0 <= start and start+2*d < 171:
                    triple = (start, start+d, start+2*d)
                    matches.append(tuple(j for j in triple if j != i))
            pairs[i].extend(matches)
    ensure(sum(map(len, pairs)) == 3*7225, "missing partner incidence")
    for i, amount in enumerate(weights):
        for k, price in enumerate(weights + [0]):
            if price < amount:
                yield [site(i)] + [edge(a, b) for a, b in pairs[i] if k not in (a, b)]


def check(root, kind, dimacs=None):
    weights, masks = inputs(root)
    rows = {"base": base, "cuts": cuts, "exchange": exchange}[kind](weights, masks)
    n, m = SIZES[kind]
    digest = sha256()
    largest = 0
    stream = dimacs.open("rb") if dimacs is not None else None

    def line(encoded, number):
        digest.update(encoded)
        if stream is not None:
            ensure(stream.readline().replace(b"\r\n", b"\n") == encoded,
                   f"{kind} DIMACS mismatch at clause {number}")

    try:
        line(f"p cnf {n} {m}\n".encode(), 0)
        count = 0
        for count, clause in enumerate(rows, 1):
            largest = max(largest, max(map(abs, clause)))
            line((" ".join(map(str, clause)) + " 0\n").encode(), count)
        ensure((largest, count) == (n, m), (kind, largest, count))
        if stream is not None:
            ensure(not stream.read(1), "trailing data")
    finally:
        if stream is not None:
            stream.close()
    return digest.hexdigest()


if __name__ == "__main__":
    base_dir = Path(__file__).resolve().parents[2]
    for choice in SIZES:
        file = Path(sys.argv[1]) / (choice + ".cnf") if len(sys.argv) == 2 else None
        print(choice, check(base_dir, choice, file))
