"""The core IR's image (`LeanVM/Guest/Image/Rec.lean`, `Walk.lean`): a record per global position, and the walk's
pieces, cut into slices.

`image()` gives the records (each function's parameters' record, its body's in pre-order, then the end record), the
pieces (`Image.pieces`: each function's parameters, top-level statements and end, then the image's end) with the
positions each takes and the arm ends each walk pops, and the cursor (`Image.Cur`) before each piece.
"""
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..'))
sys.path.insert(0, os.path.join(HERE, '..', 'bridge-cert'))
import coredata  # noqa: E402
import data  # noqa: E402

DATA = os.path.join(data.ROOT, 'Data')

K_END, K_PARAMS = 0, 20
ATOM = {'const': 1, 'add': 2, 'mul': 3, 'copy': 4, 'load': 5, 'assertEq': 6, 'assertNe': 7, 'rangeCheck': 8,
        'assertInK': 9, 'keccak': 10, 'frameAddr': 11, 'hint': 12, 'touch': 13}
STMT = {'ite': 14, 'match': 15, 'call': 16, 'callIf': 17, 'dispatch': 18, 'ret': 19}
HINT = {'witness': 0, 'bits': 1, 'bitsExp': 2, 'digitsExp': 3, 'windowsExp': 4, 'limbs': 5, 'log2Ceil': 6,
        'inverse': 7, 'alloc': 8, 'allocDyn': 9}
VALS = 97


def dest_vals(d):
    return d[1] if d[0] == 'stack' else [d[1]]


def hint_vals(h):
    """`Hint.vals`."""
    k = h[0]
    if k == 'witness':
        return dest_vals(h[2])
    if k in ('bits', 'bitsExp', 'windowsExp'):
        return [h[1]] + dest_vals(h[-1])
    if k == 'digitsExp':
        return [h[1]] + ([h[6]] if h[6] is not None else []) + dest_vals(h[7])
    if k == 'limbs':
        return [h[1]] + h[2]
    if k == 'log2Ceil':
        return dest_vals(h[1]) + [h[4]]
    if k in ('inverse', 'allocDyn'):
        return [h[1], h[2]]
    if k == 'alloc':
        return [h[1]]
    raise ValueError(h)


def own(s):
    """`Image.own`."""
    k = s[0]
    if k == 'a':
        a = s[1]
        if a[0] == 'hint':
            return hint_vals(a[1])
        if a[0] == 'const':
            return [a[1]]
        if a[0] == 'load':
            return [a[1], a[2]]
        if a[0] == 'keccak':
            return a[1] + a[2]
        if a[0] == 'frameAddr':
            return [a[1]] + a[2]
        return list(a[1:])
    if k in ('ite', 'match'):
        return [s[1]]
    if k == 'call':
        return s[2] + s[3]
    if k == 'callIf':
        return [s[1]] + s[3]
    if k == 'dispatch':
        return [s[1]] + s[3] + s[4]
    if k == 'ret':
        return s[1]
    raise ValueError(s)


def fits(x, w):
    assert 0 <= x < 1 << w, (x, w)
    return x


def record(g, kind, ctx, vals, aux=()):
    """A record (`Image.Rec`): position, kind, context, own values, then the `aux` fields `(value, width)`."""
    e, t, a = ctx
    r = fits(g, 20) | kind << 20 | fits(e, 20) << 25 | fits(t, 20) << 45 | fits(a, 20) << 65 | fits(len(vals), 12) << 85
    o = VALS
    for v in vals:
        r |= fits(v, 20) << o
        o += 20
    for x, w in aux:
        r |= fits(x, w) << o
        o += w
    return r


def aux(s):
    """What a statement's record holds after its values (`Image.AuxOf`)."""
    if s[0] == 'a':
        a = s[1]
        if a[0] == 'const':
            return [(a[2][0], 64), (a[2][1], 64)]
        if a[0] == 'load':
            return [(a[3], 32)]
        if a[0] == 'keccak':
            return [(len(a[1]), 12), (int(a[3]), 1), (int(a[4]), 1)]
        if a[0] == 'hint':
            return [(HINT[a[1][0]], 4)]
        return []
    if s[0] == 'call':
        return [(len(s[2]), 12)]
    if s[0] == 'dispatch':
        return [(len(s[3]), 12)]
    if s[0] == 'ite':
        return [(1 + size_l(s[2]), 20), (size(s), 20)]
    if s[0] == 'match':
        ends, e = [], 1
        for b in s[2]:
            e += size_l(b)
            ends.append((e, 20))
        return [(len(s[2]), 12)] + ends
    return []


def kind(s):
    return ATOM[s[1][0]] if s[0] == 'a' else STMT[s[0]]


def size(s):
    if s[0] == 'ite':
        return size_l(s[2]) + size_l(s[3]) + 1
    if s[0] == 'match':
        return sum(size_l(b) for b in s[2]) + 1
    return 1


def size_l(ss):
    return sum(size(s) for s in ss)


def visit(s, p, ctx, out, ends):
    """Statement `s` at position `p` in context `ctx` and its blocks, in pre-order (`Local.foldS`): `(s, ctx)` in
    `out`, each arm's end in `ends` as the arm starts."""
    out.append((s, ctx))
    blocks = [s[2], s[3]] if s[0] == 'ite' else s[2] if s[0] == 'match' else []
    a = p + 1
    for b in blocks:
        e = a + size_l(b)
        ends.append(e)
        q = a
        for x in b:
            visit(x, q, (e, p, a), out, ends)
            q += size(x)
        a = e


def image():
    """The records, and the pieces as `(kind, positions, ends, cursor before, function, index in it)`, `kind` one of
    `params`, `top`, `fin`, `stop`, the image's end the only piece of function `len(functions)`."""
    recs, pieces = [], []
    b, e, p = 0, 0, 0
    keys = coredata.keys(DATA)
    for j, key in enumerate(keys):
        params, body, _ = data.core_fn(data.core_texts()[key])
        g = b + p
        end = 1 + size_l(body)
        pieces.append(('params', 1, [], (b, e, p), j, 0))
        recs.append(record(g, K_PARAMS, (end, 0, 0), params))
        b, e, p = g, end, 1
        for i, s in enumerate(body):
            out, ends = [], []
            visit(s, p, (e, 0, 0), out, ends)
            pieces.append(('top', size(s), ends, (b, e, p), j, i + 1))
            q = p
            for x, c in out:
                recs.append(record(b + q, kind(x), c, own(x), aux(x)))
                q += 1
            p += size(s)
        assert p == e
        pieces.append(('fin', 0, [], (b, e, p), j, len(body) + 1))
    pieces.append(('stop', 1, [], (b, e, p), len(keys), 0))
    recs.append(record(b + p, K_END, (0, 0, 0), []))
    assert len(recs) == b + p + 1
    return recs, pieces, (b + p, 0, 0)


def slices(pieces, limit):
    """Cut the pieces into slices of at most `limit` positions, or one piece: the first piece of each."""
    cuts, n = [0], 0
    for i, (_, size_, *_) in enumerate(pieces):
        if n and n + size_ > limit:
            cuts.append(i)
            n = 0
        n += size_
    return cuts
