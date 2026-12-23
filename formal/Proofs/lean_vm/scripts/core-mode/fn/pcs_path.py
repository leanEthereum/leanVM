"""`pcs_path`'s contracts (`sigc.py`): its specializations `pcs_path__L{c}_L{w}`, a path of `w` windows at the tie `c` to
the path before it, `c < 3 + QW w`: the first path or one past the previous cap leaf (`c < 2`), one at the previous
path's position (`c = 2`), or one that parts `d = c - 3` levels below the cap's leaves (`c >= 3`), at bit `b` of window
`i`. A path's record is read by cells `REC_*`; a window's run holds, for each level `r` it hashed, its hinted sibling
at `PCS_BLK r + PCS_SIB ..` and the node above it at `PCS_BLK (r + 1)`."""
from sigseed import cell, num, ex, run, prun, sig
import fnrules

QW = fnrules.guest_const('QW')
BLK, SIB = fnrules.guest_const('PCS_BLK'), fnrules.guest_const('PCS_SIB')
PCS_REC = fnrules.guest_const('PCS_REC')
REC_WINS, REC_FOLD = fnrules.guest_const('REC_WINS'), fnrules.guest_const('REC_FOLD')
REC_LEAF, REC_REST = fnrules.guest_const('REC_LEAF'), fnrules.guest_const('REC_REST')
SPLIT_TAB, SPLIT_TAB_LEN = fnrules.guest_const('SPLIT_TAB'), fnrules.guest_const('SPLIT_TAB_LEN')
PART_ARMS = fnrules.guest_const('PCS_PART_ARMS')

# Whether the semantic part is on: the merges' exempt runs, the families' residuals and, in `fn/pcs_queries.py`, the
# folds' exempt run. It needs the registry's `sems`, `semFns`, `vgLoops` and `fams` of `CoreMode/Fn/pcs_path/` and
# `Fn/pcs_queries/`. Off, the merges, `pcs_queries` and their loops are off the route, and the ties `c <= 2` stay on it.
SEMANTIC = True

# the frame cells of `pcs_path(leaf, rec, prev, links, xi, tabs, cap, flags)`, and of its returned `0`
LEAF, REC, PREV, LINKS, XI, TABS, CAP, FLAGS, RET = range(2, 11)


def one(o, k):
    """The one cell `[o]·g^k`, as a run."""
    return run(cell(k, [(o, 1)]), num(0), num(1), 1, 0)


def records(links, xi, k):
    """Cell `k` of each record `1 <= j <= e(xi)`, `links·g^(PCS_REC j + k)`, over the parameters in cells `links` and
    `xi`: indexed by `j - 1`, which the range check of a hinted owner bounds."""
    return run(cell(PCS_REC + k, [(links, 1)]), num(0), ex(xi), PCS_REC, 0)


def run_cells(levels):
    """The cells of a window's run of `levels` levels a caller reads: its node's three, and each level's sibling and
    node above."""
    return sorted(set(range(3)) | {BLK * r + SIB + j for r in range(levels) for j in range(3)}
                  | {BLK * (r + 1) + j for r in range(levels) for j in range(3)})


def merge_of(c):
    """A merge's `(d, above, b)`: levels below the cap's leaves, the windows above the parting one, and its bit."""
    d = c - 3
    return d, d // QW, QW - 1 - d % QW


def _contract(c, w):
    pre = [cell(j, [(LEAF, 1)]) for j in range(3)]
    preR, preP, post, postR, postP = [], [], [], [], []

    def ptr(r, offs):
        # the pointer's own cell only: the cells behind it, at `offs`, are its semantic precondition's (`SEM_XPRE`)
        preR.append(r)

    def made(v, levels):
        post.append(cell(v, [(REC, 1)]))
        r = one(REC, v)
        postR.append(r)
        postP.append(prun(r, run_cells(levels)))

    wins, pwins = one(REC, REC_WINS), one(PREV, REC_WINS)
    if c < 2:
        ptr(wins, range(w + 1))
        if c == 1:
            ptr(pwins, [w])
        for v in range(w):
            made(v, QW)
    elif c == 2:
        ptr(wins, range(w + 1))
        ptr(pwins, range(w + 1))
        ptr(one(PREV, REC_LEAF), range(3))
        pre += [cell(REC_FOLD, [(REC, 1)]), cell(REC_FOLD, [(PREV, 1)])]
    else:
        _, above, b = merge_of(c)
        i = w - 1 - above
        ptr(wins, range(w + 1))
        ptr(pwins, range(i, w + 1))
        # the records of the paths before, the hinted owner's among them
        preR.append(records(LINKS, XI, REC_REST))
        ptr(records(LINKS, XI, REC_WINS), range(i, w + 1))
        preR.append(run(cell(SPLIT_TAB, [(TABS, 1)]), num(0), num(2 * SPLIT_TAB_LEN), 1, 0))
        for v in range(i):
            made(v, QW)
        if b != 0:
            # `shake_part`'s arm is runtime, and at least `b` levels (`arm_range`): each such arm gives `b` levels' cells
            made(i, b if SEMANTIC else 1)
    post.append(cell(REC_REST, [(REC, 1)]))
    return sig(range(RET), None, [RET], pre=pre, preR=preR, post=post, postR=postR, preP=preP, postP=postP)


CONTRACTS = {k: _contract(c, w) for k, (c, w) in fnrules.shapes('pcs_path').items()}

# ---- a merge's reads through the hinted owner, which no static precondition gives (its semantic precondition does,
# `CoreMode/Fn/pcs_path/`), and the windows its split tables read

_BODY = {}


def _ghosts(name, c, w, loads):
    """A merge's `(owner, orun)`, read off its body."""
    _, above, _ = merge_of(c)
    # the record read at its rest, other than this path's and the path before's (values 1 and 2)
    orec, = {x[2] for x in loads if x[3] == REC_REST and x[2] not in (1, 2)}
    orun, = {x[1] for x in loads if x[2] == orec and x[3] == w - 1 - above}
    owner, = {s[1][1][2][1][0] for s in fnrules.I.stmts(fnrules.I.CORE[name][1])
              if s[0] == 'a' and s[1][0] == 'hint' and s[1][1][:2] == ('witness', 'pcs_owners')}
    return owner, orun


def body(k):
    """`k`'s data, `(c, w, windows, ghosts)`, or None for a function that is no `pcs_path`: `windows` the values its
    loads read through a record's windows pointer as a window, `ghosts` a merge's `(owner, orun)`, the hinted owner's place and its
    run at the parting window."""
    name = fnrules.I.callee(k)
    if name not in _BODY:
        _BODY[name] = None
        shape = fnrules.shapes('pcs_path').get(name)
        if shape is not None:
            c, w = shape
            loads = [s[1] for s in fnrules.I.stmts(fnrules.I.CORE[name][1]) if s[0] == 'a' and s[1][0] == 'load']
            # a windows pointer is read at `REC_WINS` through a record: this path's or the path before's (values 1 and
            # 2), or a merge's owner's (with four windows, the cap leaf's index is at that offset too)
            orecs = {x[2] for x in loads if x[3] == REC_REST and x[2] not in (1, 2)} if c > 2 else set()
            ptrs = {x[1] for x in loads if x[3] == REC_WINS and (x[2] in (1, 2) or x[2] in orecs)}
            # offsets below `w`: cell `w` is the cap leaf's index, which no window table is read at
            windows = {x[1] for x in loads if x[2] in ptrs and x[3] < w}
            try:
                ghosts = _ghosts(name, c, w, loads) if c > 2 else None
            except (IndexError, KeyError, TypeError, ValueError):
                # a body that is not as read here: no semantic part, so its merge stays off the route
                ghosts = None
            _BODY[name] = c, w, windows, ghosts
    return _BODY[name]


def xruns(c, w, links, g):
    """A merge's exempt cells, `(ghost, bases, offset)`: the owner's record's run pointer at the parting window, cell
    `links·g^(PCS_REC (owner + 1) + i)`, and that run's sibling at the parting level. `links` the parameter's base,
    `g(j)` ghost `j`'s."""
    _, above, b = merge_of(c)
    return [(0, ((links, 1), (g(0), PCS_REC)), PCS_REC + w - 1 - above)] + \
        [(1, ((g(1), 1),), BLK * b + SIB + t) for t in range(3)]


def _param(k, cell_):
    """The value of `k`'s parameter in frame cell `cell_`."""
    return fnrules.I.CORE[fnrules.I.callee(k)][0][cell_ - 2]


def _links(k):
    return _param(k, LINKS)


def _xpre(k):
    c, w, _, ghosts = body(k)
    if ghosts is None:
        return (), []
    return ghosts, [((bs, off), 1, ((), 0), ((), 1)) for _, bs, off in xruns(c, w, _links(k), lambda j: ('g', j))]


def sub(k, cl):
    """A read of the owner's record or run: the one cell of its ghost's run."""
    d = body(k)
    if d is None or d[3] is None:
        return None
    links, GB = _links(k), fnrules.I.GB
    for (_, bs, off), (_, gbs, _) in zip(xruns(d[0], d[1], links, lambda j: d[3][j]),
                                        xruns(d[0], d[1], links, lambda j: GB + j)):
        if cl == (tuple(sorted(bs)), off):
            return ('under', None, ('sub', cl, ((tuple(sorted(gbs)), off), 1, ('num', 0), ('num', 1))))
    return None


def ghost(k, r):
    """`CoreMode.vgSub`: such a read in its ghost's run, stated under a site's path or bare."""
    if r[0] == 'under':
        r = r[2]
    if r[0] != 'sub':
        return False
    s = sub(k, r[1])
    return s is not None and s[2] == r


# a path window's patterns: `[g^n] = n`, `n < 2^QW`
WIN = 2 ** QW


def fam(k, r):
    """Its own family (`CoreMode.Own.pcs_path.fams`): a window `w` read through a record's windows pointer is a path
    window's, `e(w·g^j) < n`, `2^QW + j <= n`; a merge's hinted owner is an earlier path, `e(owner) < e(xi)`, as its
    range check against the runtime bound `xi` says."""
    d = body(k)
    if d is None:
        return False
    if r[0] == 'under':
        r = r[2]
    if d[3] is not None and r == ('lt', ('val', d[3][0]), ('val', _param(k, XI))):
        return True
    part = _part(k)
    if part is not None and r == ('lt', ('num', part[1] - 1), ('val', part[0])):
        return True
    if r[0] != 'lt' or r[2][0] != 'num':
        return False
    x = r[1]
    m = (((x[1], 1),), 0) if x[0] == 'val' else x[1] if x[0] == 'mono' else None
    return m is not None and len(m[0]) == 1 and m[0][0][1] == 1 and m[0][0][0] in d[2] and \
        WIN + m[1] <= r[2][1] < 2 ** 62


_PART = {}


def _part(k):
    """A merge's part dispatch at bit `b >= 2`, `(x, lo)`: its selector value and the least arm a merge takes there,
    `2^b - 2` (`shake_part`'s arms of `b` levels and more); else None."""
    d = body(k)
    if d is None or d[0] <= 2 or merge_of(d[0])[2] < 2:
        return None
    name = fnrules.I.callee(k)
    if name not in _PART:
        xs = {s[1] for s in fnrules.I.stmts(fnrules.I.CORE[name][1])
              if s[0] == 'dispatch' and s[2] and fnrules.src(fnrules.I.callee(s[2][0])) == 'shake_part'}
        _PART[name] = (xs.pop(), 2 ** merge_of(d[0])[2] - 2) if len(xs) == 1 else None
    return _PART[name]


def arm_range(k, x, n=None):
    """The arms `[lo, hi)` a dispatch over selector `x` can take on an honest run (`emitc.dispatch`): a part's, those of
    at least `b` levels."""
    part = _part(k)
    return (part[1], PART_ARMS) if part is not None and part[0] == x else None


def fact(EM, base):
    """The solver's facts of the family (`fam`), stated under the site's path."""
    def f(self, st, a, b):
        d = body(self.k)
        g = tuple(dict.fromkeys(self.X.path))
        if d is not None and d[3] is not None and a == (((d[3][0], 1),), 0) and b == (((_param(self.k, XI), 1),), 0):
            r = ('lt', ('val', d[3][0]), ('val', _param(self.k, XI)))
            return [self.use(('pcsowner', g), ('under', g, r))]
        if d is None or b[0] or not WIN + a[1] <= b[1] < 2 ** 62 or len(a[0]) != 1 or a[0][0][1] != 1 \
                or a[0][0][0] not in d[2]:
            return None
        w = a[0][0][0]
        x = ('val', w) if a[1] == 0 else ('mono', (((w, 1),), a[1]))
        return [self.use(('pcswin', w, a[1], b[1], g), ('under', g, ('lt', x, ('num', b[1]))))]
    return f


SEM_XPRE = {_k: (lambda _k=_k: _xpre(_k)) for _k, (_c, _w) in fnrules.shapes('pcs_path').items() if _c > 2} if SEMANTIC else {}
if not SEMANTIC:
    del sub, ghost, fam, fact, arm_range

# its own Lean files beside its B1 proofs' `B1/` modules and its `CoreMode/Fn/<f>/` (`fnreg.own_files`): what a change to
# it alone may change, by hand
OWN = []
