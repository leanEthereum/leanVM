# Readers for `verify_bus_balance`'s fuzzing (`bus_b2_cuts.py`): the `Layout`, the transcript and the `BusResult`
# as `Rv64mcFaithful/ProofF/Bus/Pending.lean`'s `LayoutAtH`, `TranscriptAtH` and `VerifyBusBalance/Defs.lean`'s
# `BusResultAtH` lay them out (`Rv64mc/GenF/Layouts.lean`). Each reader returns the value and the blocks it owns, in
# the Lean predicate's order. Standard library only.
from llff import align_size
from contracts import vbb_model as VM


LIMIT = 1 << 22


def words(e, a, n):
    if n > LIMIT:
        raise ValueError('read of %d words' % n)
    return [e.peek(a + 8 * k) for k in range(n)]


def hdr(e, a):
    """A `Vec` header `(cap, ptr, len)`; a length past `LIMIT` (no fixture's) is refused, so that a reader given a
    corrupted header fails instead of walking memory."""
    cap, ptr, ln = words(e, a, 3)
    if ln > LIMIT:
        raise ValueError('vec length %d' % ln)
    return cap, ptr, ln


def buf(cap, ptr, sz):
    return [] if cap == 0 else [(ptr, align_size(sz * cap))]


def evec(e, a, limit=1 << 22):
    cap, ptr, ln = words(e, a, 3)
    if ln > limit:
        raise ValueError('vec length %d' % ln)
    w = words(e, ptr, 2 * ln)
    return [(w[2 * k], w[2 * k + 1]) for k in range(ln)], buf(cap, ptr, 16), (cap, ptr, ln)


def form(e, a):
    """`FormAtH`: the terms' buffer, then each monomial's."""
    cap, ptr, ln = hdr(e, a)
    bs, terms = buf(cap, ptr, 40), []
    for k in range(ln):
        t = ptr + 40 * k
        mc, mp, ml = words(e, t, 3)
        bs += buf(mc, mp, 8)
        terms.append((words(e, mp, ml), (e.peek(t + 24), e.peek(t + 32))))
    return terms, bs


def forms(e, a):
    """`FormsAtH`: a `Vec<Form>`."""
    cap, ptr, ln = hdr(e, a)
    bs, out = buf(cap, ptr, 24), []
    for k in range(ln):
        f, b = form(e, ptr + 24 * k)
        out.append(f)
        bs += b
    return out, bs


def form_vecs(e, a):
    """`FormVecsAtH`: a `Vec<Vec<Form>>`."""
    cap, ptr, ln = hdr(e, a)
    bs, out = buf(cap, ptr, 24), []
    for k in range(ln):
        f, b = forms(e, ptr + 24 * k)
        out.append(f)
        bs += b
    return out, bs


def blocks(e, a):
    cap, ptr, ln = hdr(e, a)
    bs, out = buf(cap, ptr, 48), []
    for k in range(ln):
        b = ptr + 48 * k
        co, cb = forms(e, b)
        bs += cb
        out.append(dict(coords=co, log_rows=e.peek(b + 24), rows=e.peek(b + 32), owner=e.peek(b + 40)))
    return out, bs


def layout(e, a):
    """The `Layout` at `a` (`LayoutAtH`'s fields `verify_bus_balance` reads) and its tables' and blocks' buffers."""
    cap, ptr, ln = hdr(e, a)
    bs, tables = buf(cap, ptr, 80), []
    for k in range(ln):
        t = ptr + 80 * k
        pad, pb, _ = evec(e, t)
        tables.append(pad)
        bs += pb
    lo = dict(log_memory=e.peek(a + 152), log_bytecode=e.peek(a + 160), tables=tables, bytecode=e.peek(a + 144))
    for name, off in (('push', 24), ('pull', 48), ('count', 72)):
        lo[name], b = blocks(e, a + off)
        bs += b
    return lo, bs


def bytecode(e, a):
    """`BytecodeAtH`: `len`, each block's members `(word, positions)`, and its blocks."""
    ln, bp, nb = e.peek(a + 24), e.peek(a + 8), e.peek(a + 16)
    blks, bbs = [], buf(e.peek(a), bp, 24)
    for k in range(nb):
        mc, mp, ml = words(e, bp + 24 * k, 3)
        bbs += buf(mc, mp, 32)
        ms = []
        for j in range(ml):
            w, pc, pp, pl = words(e, mp + 32 * j, 4)
            bbs += buf(pc, pp, 2)
            ms.append((w, [(e.peek((pp + 2 * i) // 8 * 8) >> (8 * ((pp + 2 * i) % 8))) & 0xffff for i in range(pl)]))
        blks.append(ms)
    return (ln, blks), bbs


def transcript(e, a):
    """`TranscriptAtH`: the sponge (`ground` at 0, `state` at 24, `pending` at 224, `n_pending` at 320), the proof's
    stream through `proof` (328), `stream_offset` (336), `checked` (352); and the proof's stream buffer."""
    t = VM.T()
    t.ground = (e.peek(a + 8), e.peek(a + 16)) if e.peek(a) == 1 else None
    t.state = words(e, a + 24, 25)
    t.n = e.peek(a + 320)
    t.pending = [((e.peek(a + 224 + 24 * k), e.peek(a + 232 + 24 * k)), e.peek(a + 240 + 24 * k)) for k in range(4)]
    q = e.peek(a + 328)
    stream, sb, _ = evec(e, q)
    t.stream, t.off, t.checked = stream, e.peek(a + 336), e.load(a + 352, 1) == 1
    return t, q, sb


def ground_tag(e, a):
    return e.peek(a)


def claims(e, a):
    cap, ptr, ln = hdr(e, a)
    bs, out = buf(cap, ptr, 48), []
    for k in range(ln):
        c = ptr + 48 * k
        pt, pb, _ = evec(e, c)
        bs += pb
        out.append((e.peek(c + 24), pt, (e.peek(c + 32), e.peek(c + 40))))
    return out, bs


def bus_result(e, a):
    """`BusResultAtH`: the claims, `bytecode_point`, `point`, `forms`, `totals`, and their blocks in that order."""
    cl, b1 = claims(e, a)
    bp, b2, _ = evec(e, a + 24)
    pt, b3, _ = evec(e, a + 48)
    fs, b4 = form_vecs(e, a + 72)
    tot, b5, _ = evec(e, a + 96)
    return (cl, bp, pt, fs, tot), b1 + b2 + b3 + b4 + b5
