# The levels' Johnson certificates of `LeanVM.Protocol.Whir.Params.Deployed`'s `certTable`: for every
# admissible shape `(mu, R)` and level, `(κ, R, e, s)`, the slack `η = e / 2^22` and the bracket
# `s / 2^40 ≤ √ρ₋ ≤ (s + 1) / 2^40`. Prints the table as Lean. Untrusted: `shapeOK_all` checks it.
#
# From level 1 on, the slack balances the fold group (the exception count falls with `η`) against
# the query group (`((A - 1)/n)^t` grows with `η`, `A = thrHi`). Level 0 takes the largest slack at
# which all its groups are at most `2^-128`, the next level's certificate fixed: its list, which
# every front group and the extractor's lifted rounds pay for, is then the shortest.
#
# Run from this directory: `python3 -I gen.py > /tmp/table.lean`.
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from est import F, N, comb, groups, ladder, level_bits, lg, sqrtcert, vals  # noqa: E402

B = 128


def query_ok(l, c, nxt):
    """The query group at `2^-B` after the `17`-bit grind, in integers, as `Deployed.lean`."""
    v = vals(c)
    n, t = v['n'], l['t']
    if nxt is None:
        return (v['A'] - 1) ** t * 2 ** (B - 17) <= n ** t
    L1 = vals(nxt)['L']
    return ((v['A'] - 1) ** t * 2 ** 192 + (t + 1) * L1 * n ** t) * 2 ** (B - 17) <= n ** t * 2 ** 192


def level_ok(l, c, nxt):
    v = vals(c)
    if not v['ok']:
        return False
    fold = (2 * v['L'] + 2 ** (l['fold'] - 1) * v['exc']) * 2 ** B <= 2 ** 192
    ood = nxt is None or comb(vals(nxt)['L'], 2) * c[0] * 2 ** B <= 2 ** 192
    return fold and ood and query_ok(l, c, nxt)


def best(l, nxtL=2 ** 18):
    """The slack that balances the fold and query groups, the next list taken as `nxtL`."""
    k, R = l['kappa'], l['R']
    s = sqrtcert(k, R)

    def bits(e):
        v = vals((k, R, e, s))
        if not v['ok']:
            return (-1, -1)
        fb = -lg(F(2 * v['L'] + 2 ** (l['fold'] - 1) * v['exc'], 2 ** 192))
        qb = 17 - lg(F(v['A'] - 1, v['n']) ** l['t'] + F((l['t'] + 1) * nxtL, 2 ** 192))
        return (fb, qb)

    lo, hi = 1, N // 4
    while hi - lo > 1:
        m = (lo + hi) // 2
        fb, qb = bits(m)
        if fb < qb:
            lo = m
        else:
            hi = m
    return max(range(max(1, lo - 3), hi + 4), key=lambda e: min(bits(e)))


def best0(l, nxt):
    """Level 0's largest slack with every group at `2^-B`."""
    k, R = l['kappa'], l['R']
    s = sqrtcert(k, R)
    lo, hi = 1, N
    assert query_ok(l, (k, R, lo, s), nxt) and not query_ok(l, (k, R, hi, s), nxt)
    while hi - lo > 1:
        m = (lo + hi) // 2
        if query_ok(l, (k, R, m, s), nxt):
            lo = m
        else:
            hi = m
    e = lo
    while not level_ok(l, (k, R, e, s), nxt):
        e -= 1
    assert e >= 1
    return e


def main():
    rows = []
    for R in range(1, 5):
        row = []
        for mu in range(16, 31):
            lv = ladder(mu, R)
            certs = [(l['kappa'], l['R'], best(l), sqrtcert(l['kappa'], l['R'])) for l in lv]
            certs[0] = (certs[0][0], certs[0][1], best0(lv[0], certs[1]), certs[0][3])
            for i, l in enumerate(lv):
                nxt = certs[i + 1] if i + 1 < len(lv) else None
                assert level_ok(l, certs[i], nxt), (mu, R, i)
            L0 = vals(certs[0])['L']
            assert L0 <= 2 ** 12
            bits = [level_bits(l, certs[i], certs[i + 1] if i + 1 < len(lv) else None)
                    for i, l in enumerate(lv)]
            print(mu, R, ' '.join('%.2f' % b for b in bits), 'L0=%d' % L0, file=sys.stderr)
            row.append(certs)
        rows.append(row)
    out = ['def certTable : List (List (List (ℕ × ℕ × ℕ × ℕ))) :=', '  [']
    for r, row in enumerate(rows):
        out.append('    -- rate exponent %d, stack sizes 16 to 30' % (r + 1))
        out.append('    [')
        for j, certs in enumerate(row):
            end = ',' if j + 1 < len(row) else ']' + (',' if r < 3 else ']')
            cells = ['(%d, %d, %d, %d)' % c for c in certs]
            line = '      ['
            for k, cell in enumerate(cells):
                piece = cell + (', ' if k + 1 < len(cells) else ']' + end)
                if len(line) + len(piece.rstrip()) > 100:
                    out.append(line.rstrip())
                    line = '        '
                line += piece
            out.append(line)
    print('\n'.join(out))


if __name__ == '__main__':
    main()
