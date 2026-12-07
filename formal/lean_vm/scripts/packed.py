"""Packed numbers for the Lean checkers of `LeanVM/Guest/Packed/`, for the generators that write their certificates.

- `nat_hex(n)`: the Lean literal `nat_hex% "…"` of `n` (`Packed/NatLit.lean`), read in time quasi-linear in its length.
- `bits(xs)`: the literal of the bitset of `xs`.
- `ntree(items, val)`: the literal of an `NTree` search tree (`CoreMode/Fam/TabDefs.lean`).
- `pack(values, w)`: the vector whose lane `i` of `w` bits is `values[i]` (`Packed.lane`).
"""


def nat_hex(n):
    """The Lean literal of `n`."""
    return f'nat_hex% "{n:x}"'


def bits(xs):
    """The literal of the bitset with bit `x` set for each `x` of `xs`."""
    return nat_hex(sum(1 << x for x in set(xs)))


def ntree(items, val, ind='  '):
    """A balanced `NTree` literal over sorted `(key, value)` items."""
    if not items:
        return '.leaf'
    m = len(items) // 2
    k, v = items[m]
    return '(.node %d %s\n%s%s\n%s%s)' % (k, val(v), ind, ntree(items[:m], val, ind + ' '), ind,
                                         ntree(items[m + 1:], val, ind + ' '))


def pack(values, w):
    """The vector of lanes `values`, each below `2^w`, joined by halves."""
    values = list(values)
    assert all(0 <= v < 1 << w for v in values)

    def go(lo, hi):
        if hi - lo <= 64:
            n = 0
            for v in reversed(values[lo:hi]):
                n = n << w | v
            return n
        mid = (lo + hi) // 2
        return go(lo, mid) | go(mid, hi) << (w * (mid - lo))

    return go(0, len(values))

