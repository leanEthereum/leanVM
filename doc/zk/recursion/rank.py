"""Check a nonzero minor for the multiplication rows in the random hints note.

All arithmetic here takes place in a subfield of K. Each of the three
conjugates of a formal E variable can take a separate value after splitting E.
The check concerns a linear map in the prover's hints for fixed challenges.
"""

def product(a, b):
    """Multiply in GF(256) with modulus X^8 + X^4 + X^3 + X + 1."""
    out = 0
    while b:
        if b & 1:
            out ^= a
        b >>= 1
        a <<= 1
        if a & 256:
            a ^= 0x11B
    return out


mul = [bytes(product(i, j) for j in range(256)) for i in range(256)]
inverse = [0] + [row.index(1) for row in mul[1:]]


def rank(rows):
    """Return the row rank by elimination."""
    basis = {}
    for row in rows:
        for i in range(len(row)):
            a = row[i]
            if not a:
                continue
            if i in basis:
                row = bytes(x ^ y for x, y in zip(row, basis[i].translate(mul[a])))
            else:
                basis[i] = row.translate(mul[inverse[a]])
                break
    return len(basis)


def equality(point):
    """Return the multilinear equality weights in increasing index order."""
    w = bytes([1])
    for x in point:
        w = w.translate(mul[x ^ 1]) + w.translate(mul[x])
    return w


def positions(index):
    """Select eight of the sixteen rows of residue 15 in a block."""
    state = 1 + index
    result = []
    while len(result) < 8:
        state = (1664525 * state + 1013904223) % (1 << 32)
        k = state >> 28
        if k not in result:
            result.append(k)
    return result


def fold_top(values, point):
    """Fold the last coordinate."""
    n = len(values) // 2
    return bytes(a ^ mul[point][a ^ b] for a, b in zip(values[:n], values[n:]))


def reserve(index):
    """Return whether all sixteen rows of residue 15 carry a fresh word."""
    return index < 640 and index % 64 < 16


def profiles(log_blocks, early=False):
    """Return the coefficients of the exposed linear forms on the reserved rows."""
    n = log_blocks + 4
    active = [16 * i + k for i in range(1 << log_blocks)
              for k in (range(16) if early and reserve(i) else positions(i))]
    b = bytearray([1]) * (1 << n)
    for i in active:
        b[i] = 0
    zeta = list(range(13, 13 + n))
    point = list(range(57, 57 + n))
    ratio = 193
    other = [list(range(base, base+n)) for base in (98, 131)]
    if early:
        zeta[8] = 1
        point[9] = other[0][9] = other[1][9] = 1
    rows = [equality(point)] + [equality(p) for p in other]
    for j in reversed(range(n)):
        low = equality(zeta[:j])
        high = equality(point[j + 1 :])
        d = bytes(x ^ y for x, y in zip(b[: 1 << j], b[1 << j :]))
        part = bytes(mul[x][y] for x, y in zip(low, d))
        rows.append(b"".join((part + part).translate(mul[x]) for x in high))
        if j >= 1:
            part = bytes(mul[x][ratio ^ y] for x, y in zip(equality(zeta[: j + 1]), b))
            rows.append(b"".join(part.translate(mul[x]) for x in high))
        b = fold_top(b, point[j])
    return rows, active


def check(log_blocks):
    """Check the map on each of 32 disjoint sets of blocks."""
    rows, active = profiles(log_blocks)
    blocks = [[] for _ in range(32)]
    for i in active:
        j = i >> 4
        blocks[((j >> 5) ^ j) & 31].append(i)
    ranks = [rank([bytes(w[i] for i in block) for w in rows]) for block in blocks]
    print(log_blocks, len(rows), ranks)
    assert all(r == len(rows) for r in ranks)


if __name__ == "__main__":
    check(10)
