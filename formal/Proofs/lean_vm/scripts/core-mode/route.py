"""The functions' contracts (`Mode.Sig`, `sigc.py`'s), parsed, which `callc.py`, `loopcc.py` and `heapall.py` translate
into heap signatures (`sigs()`), and their cells over the parameters (`mono_cell`, `run_points`)."""
import os, sys
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from compiled import parse, split_top  # noqa: E402

FIELDS = 'pc entry self pre preR term ret post postR postL preP postP postLP retV postT postC'.split()


SIGS = None


def sigs():
    """Each function's contract (`Mode.Sig`), by key, fields parsed: `sigc.py`'s (its rule file's or as written)."""
    global SIGS
    if SIGS is not None:
        return SIGS
    import sigc
    lits, _ = sigc.signatures()
    out = {}
    for k, text in lits.items():
        parts = split_top(text)
        assert len(parts) == 15, k
        out[k] = dict(pc=None, **{f: parse(v) for f, v in zip(FIELDS[1:], parts)})
    SIGS = out
    return out


def mono_cell(G, np, m):
    """`monoC` with `monoOk`: the cell `(bases, off)` over parameter numbers, or None."""
    fp, k, bs = m
    if fp != 0: return None
    out = []
    for b, e in bs:
        if b[0] != 'fr': return None
        o = b[1]
        if not (o in G['entry'] and 2 <= o and o - 2 < np and o < 2 ** 28): return None
        out.append((o - 2, e))
    return (tuple(out), k)


def run_points(G, np):
    """The points of the signature's preconditions' runs of constant bounds (`CoreMode.preIn`)."""
    out = []
    for q, lo, hi, S, d in G['preR']:
        c = mono_cell(G, np, q)
        if c is None or lo[0] != 'num' or hi[0] != 'num': continue
        out += [(c[0], c[1] + S * (lo[1] + j) + d) for j in range(hi[1] - lo[1])]
    return out
