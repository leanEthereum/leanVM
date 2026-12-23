"""The heap check's lean items (`LeanVM/Guest/CoreMode/HeapLoc.lean`, `HLoc`): each function's tables and stream
of items, and the kernel's checks of them in pieces, from `heapc.py`'s pass.

`heapc.py` runs `heapOkC` step for step on the certificates of `callc.py` (bodies with calls, each arm of a split)
and `loopcc.py` (loop helpers). Here the same pass runs with the rows of its state's entries: each entry a check
reads is a table row (`W`, `R`, `F`, `E`, `A`, `PF`, `Q`, `EQ`) live where the entry is, and each step's checks
become items citing those rows, in walk order (HeapLoc's module doc gives the encoding). Where the item has a choice
(a witness's kind, a coverage bound, a loop guarantee's slots), it is the one `heapc.py`'s model of the old checks
accepts, which the item's check mirrors. The functions of `HEAPC` keep the old check; every other function must be
covered, the core route's modules (`core.py`) taking each one's `Fn.«f».heap_okL` (`--scan` tallies why one is not).

Per certificate: the tables, the stream cut at top-level statements into pieces of about `UNIT` positions and items,
each piece's items (`HLoc.items`) and walk (`HLoc.pieceOk`, the last `HLoc.walkOk`) checked by the kernel in their
`HeapLocK.lean` forms (`items_of_K`, `pieceOk_of_K`, `walkOk_of_K`), chained
into `okBody`, `okLoop` or, for a split, each arm's `okBody` into `okSplit`, or, at a dispatch's selector `x`, each
arm `r`'s `okArm` into `okSel` (the arm solved at the root `arm x r`, `x`'s monomial `g^r`, its word's row kind 10
`lv = 1`; `sel_certs`): `Fn.«f».heap_okL`. The modules are `GenHL/` (this script's alone): the functions of a group
of packs (`genfiles.pack_group`) share modules `GenHL/<group>/Heap<i>.lean`, each of about `GROUP_BUDGET` units; a
function over `BUDGET` has its own,
`GenHL/<pack>/<f>/Data.lean` (its data), `Pieces<i>.lean` (its pieces' checks, of about `PIECES` units) and `Ok.lean`
(the smallest part of the pieces, the checks of its data alone and the chain).

Usage (from formal/Proofs/lean_vm): python3 -I scripts/core-mode/heaploc.py [--check] [--scan] [--fn NAME,...]
[--pack PACK,...] (`--fn` and `--pack` write the modules of those functions' groups of packs only, removing none)
"""
import bisect
import collections
import contextlib
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.path.append(os.path.join(HERE, '..'))
import genfiles  # noqa: E402
import packed  # noqa: E402
import infer as I  # noqa: E402
import heapc as C  # noqa: E402

LEAN_VM = os.path.normpath(os.path.join(HERE, '..', '..'))
GEN = os.path.join(LEAN_VM, 'LeanVM', 'Guest', 'CoreMode', 'Gen')
OUT = os.path.join(LEAN_VM, 'LeanVM', 'Guest', 'CoreMode', 'GenHL')
HEADER = genfiles.header('core-mode/heaploc.py')

# the functions whose heap check stays `heapOkC`'s (`CoreMode.heapOkC_spec`, in the core route's modules), each with
# what the items would need to cover it; `callc.py`'s heap windows (`heapwin.py`, `GenW/`, `HeapCWin*.lean`) exist
# only for these, and go once the list is empty
HEAPC = {
    'check_opening_terminal': "an arm reading the guarantees of an earlier dispatch's arm on its selector (`condSt`)",
    'verify_sub': 'a walk split at its two selectors that are no parameters, and a constant ghost word at a call',
    'rs_eq_run': 'kind 18 `lv = 5` rebasing backward with constant bounds (`Q.hi` below `R.hi`)',
    'shared_selector_tables': "a bound between monomials from its dispatch on a product, which no arm's root gives",
    'verify_keccak': "a table of runs at words, for the runs a callee's `postQ` promotes at a load",
    'verify_bus_gkr': 'kind 18 `lv = 1` with `Q` inside `R` by coverage bounds (as kind 6), not only by a `subR`',
    'pcs_claim': "a split whose arms use residuals under the arm's condition, which `okSplit`'s arms (`okBody`, an empty "
                 'root) do not hold',
}


def in_heapc(k):
    """Whether `k`'s heap check is `heapOkC`'s (`HEAPC`, or a certificate naming frame run cells at calls, `HCert.fac`,
    or a loop helper's guaranteed at return, `HCert.fas`, which the items do not read)."""
    return k in HEAPC or k in fac_fns()


_FAC = []


def fac_fns():
    """The functions whose certificate names frame run cells at calls or reads (`HCert.fac`, `far`), and the loop
    helpers whose certificate names frame run cells at return (`HCert.fas`)."""
    if not _FAC:
        _FAC.append({k for R, loop in results() for k in R
                     if getattr(R[k].get('cert'), 'fac', None) or getattr(R[k].get('cert'), 'far', None) or
                     loop and getattr(R[k].get('cert'), 'fas', None)})
    return _FAC[0]


import fnrules  # noqa: E402
# (the claim lists' walks, at each entry size)
HEAPC.update({k: why for f, why in (
    ('claim_list_chain', "a run needed among the last cells of a run made up below a strided run's bound (`ptsIn`), "
                         'residues split at a constant (`runOkC`), a cell of a made-up run at a call (`der`)'),
    ('child_claim_list_any', 'a cell of a made-up run at a call (`der`)'),
    ('child_claim_list_mono', 'a cell of a made-up run at a load (`der`)')) for k in fnrules.shapes(f)})
# (`opening_first`'s specializations)
HEAPC.update({k: "a pointer run's needed offsets not from `0` (`rngOf`): its stored run's windows"
              for k in fnrules.shapes('opening_first')})
# (`level_positions`' specializations: their squeeze rows' sponge cells, `8` on)
HEAPC.update({k: "a pointer run's needed offsets not from `0` (`rngOf`): a squeeze row's sponge cells"
              for k in fnrules.shapes('level_positions')})
# (the records carrying a sponge pointer, the sponge's cells `8` on: the GKR layers', the Keccak layers' rounds',
# `verify_keccak`'s rounds', `aggregate_claims`' pending records, leanPCS's fold rounds' chain and its levels' chain, and
# the functions passing them on)
HEAPC.update({k + s: "a pointer run's needed offsets not from `0` (`rngOf`): a record's sponge cells"
              for f, ss in (('gkr_layer', ('', '_loop0')), ('gkr_layers', ('', '_loop0')), ('gkr_last_layers', ('',)),
                            ('keccak_layer', ('', '_loop0', '_loop1')), ('verify_keccak', ('_loop0',)),
                            ('aggregate_claims', ('', '_loop0')), ('pcs_fold_rounds', ('', '_loop0')),
                            ('pcs_open', ('_loop0',)))
              for k in fnrules.names(f) for s in ss})
# (leanPCS's paths: a path record's cells are needed from a later offset, and a merged path dispatches on its part)
HEAPC.update({k: "a pointer run's needed offsets not from `0` (`rngOf`), and a dispatch that is no match of calls"
              for k in fnrules.names('pcs_path')})
# (leanPCS's tree of a level: its two top-level dispatches, on the cap's and on the window count's selector)
HEAPC.update({k: 'a top-level dispatch whose arms return values' for k in fnrules.names('pcs_tree')})
# (leanPCS's queries of a level: a pointer run witnessed empty whose bounds are no constants)
HEAPC.update({k: "an empty pointer run of bounds that are no constants (`ptrROk`'s `empty`)"
              for k in fnrules.names('pcs_queries')})
# (their loops: an iteration dispatches on its path's tie at the top level, which is no match of calls)
HEAPC.update({k + '_loop0': 'a loop body with a top-level dispatch that is no match of calls'
              for k in fnrules.names('pcs_queries')})
# (leanPCS's levels, its final level and its opening: split on a selector, each arm from its condition)
HEAPC.update({k: "a split whose arms start on their conditions (`HCert.rooted`): `okSplit` starts them on none"
              for f in ('pcs_level', 'pcs_final', 'pcs_open') for k in fnrules.names(f)})

# (leanPCS's glued part: its dispatch's arms write a block of inverses that a later call reads below a loaded count; an
# arm solved at its root bounds the count by the arm's constant, a residual the unsplit certificate does not hold)
HEAPC.update({'pcs_glued': "an arm's residuals at its root that are not the unsplit certificate's (`sel-res`): the "
                           "bound of a loaded count by the arm's constant"})

# while a function of `DISPL` is walked: its top-level dispatches as matches
DISP_ON = False

# the functions whose top-level dispatches the walk reads as matches of their calls (`HLoc.okDisp`, `disp_low`)
DISPL = {'verify_tables'} | {k + '_loop0' for k, s in fnrules.shapes('opening_queries').items() if s[0] == 1}

# a piece's and a module's size, in positions plus items
UNIT = 1500
BUDGET = 15000
# a module of a group's functions: a module's imports cost as much as a few small functions' checks
GROUP_BUDGET = 4 * BUDGET
# a long function's pieces' modules' size: a module's imports cost as much as a few pieces
PIECES = 45000

M20, M21, M32 = 2 ** 20, 2 ** 21, 2 ** 32
NONE = M20 - 1              # no row, no position
MONO = M20 - 2              # a side the walk reads as a monomial
FULL = NONE * M20           # the entry rows' scope `(0, 2^20 - 1, 0)`
LANE = 64                   # bits per table lane
CHUNK = 128                 # lanes per table chunk (`HLoc.chunk`)

# the item's fields: name, bit offset, width
LAYOUT = (('kind', 0, 5), ('p', 5, 20), ('c', 25, 64), ('r1', 89, 20), ('r2', 109, 20), ('r3', 129, 20),
          ('r4', 149, 20), ('J', 169, 64), ('X', 233, 64), ('lv', 297, 4), ('hv', 301, 4), ('Y', 305, 64),
          ('Z', 369, 20), ('Vl', 389, 32), ('Vh', 421, 32))
FIELD = {n: (o, w) for n, o, w in LAYOUT}


class K:
    """The item kinds (HeapLoc's table of kinds)."""
    EV, PRE, RUN_C, RUN_FC, SUB, IDX, COV, LOAD, MUL, COPY, CONST, FACT, PFU, BASE, DIV, HINT = range(16)
    JOIN, SRC, PERM, IRUN, IRET, RDEF, RETM, FAC, ADD, SUM, QCOV, PTS, PFD, QD, PFR, PREP = range(16, 32)


# the table and row an item defines: by `r4` (none when `NONE`), by `r1`, or a join's by its level
DEF_R4 = {K.LOAD: 'W', K.PFD: 'PF'}
DEF_R1 = {K.HINT: 'R', K.RDEF: 'R', K.FACT: 'F', K.MUL: 'E', K.COPY: 'E', K.CONST: 'E', K.BASE: 'E', K.DIV: 'E',
          K.IRET: 'E', K.ADD: 'A', K.QD: 'Q'}
TABLES = ('W', 'R', 'F', 'E', 'A', 'PF', 'Q', 'EQ')


class Unsup(Exception):
    """A function the encoding does not cover: the reason first."""


class DMatch(tuple):
    """A top-level `dispatch x fs args rets` as the walk reads it (`HLoc.dispL`): `match_ x` of one call per callee,
    the dispatch last."""
    __slots__ = ()


def disp_low(ss):
    """`HLoc.dispL`: each top-level dispatch as a `match` of its calls."""
    return [DMatch(('match', s[1], [[('call', f, s[3], s[4])] for f in s[2]], s)) if s[0] == 'dispatch' else s
            for s in ss]


def item(**f):
    """The item of fields `f`, the others `0`."""
    v = 0
    for n, (o, w) in FIELD.items():
        x = f.get(n, 0)
        assert 0 <= x < 1 << w, (n, x, f)
        v |= x << o
    return v


def field(x, name):
    o, w = FIELD[name]
    return x >> o & ((1 << w) - 1)


def scope(lo, hi, b):
    """A scope lane: live on `[lo, hi)`, certified at the top level of the block from `b`."""
    return lo + hi * M20 + b * M20 * M20


def def_scope(q, ctx):
    """`defSc`: the scope of a row defined at `q` in the block `ctx = (end, _, start)`."""
    return scope(q + 1, ctx[0], ctx[2])


def pk(*vs):
    """Value numbers packed (`pk2`, `pk3`), each below `2^21`."""
    if any(not 0 <= v < M21 for v in vs):
        raise Unsup('v21')
    return sum(v << (21 * i) for i, v in enumerate(vs))


def rng_got(offs):
    """`rngGot`: a guaranteed offset list `[0, k)` as `k`, another as `0`."""
    return len(offs) if list(offs) == list(range(len(offs))) else 0


def rng_ab(offs):
    """`rngAB`: an offset list that is a range `[a, b)` as `(a, b)`, another as `None`."""
    a = offs[0] if offs else 0
    return (a, a + len(offs)) if list(offs) == list(range(a, a + len(offs))) else None


def rng(offs):
    """`rngOf`: a needed offset list, which must be `[0, k)`, as `k`."""
    if list(offs) != list(range(len(offs))):
        raise Unsup('offs')
    return len(offs)


def size(ss):
    """The positions of a block (`Local/Pos.lean`'s `size`)."""
    n = 0
    for s in ss:
        if s[0] == 'ite':
            n += size(s[2]) + size(s[3])
        elif s[0] == 'match':
            n += sum(size(a) for a in s[2])
        n += 1
    return n


class GSt(C.St):
    """`heapc.py`'s state with its entries' rows: `rw` an event's serial to its `('W', row)` (or `('R', row)`, a
    hint's points), `rr` a run's serial to its `R` row, `re` a value to its `E` row, `rpf` and `rq` a pointer fact's
    and a pointer run's serials to their `PF` and `Q` rows, `rsrc` a load's source value to its `W` row."""
    __slots__ = ('rw', 'rr', 're', 'rpf', 'rq', 'rsrc')
    ROWS = __slots__

    def __init__(self):
        super().__init__()
        for a in self.ROWS:
            setattr(self, a, {})

    def copy(self):
        s = GSt()
        for a in C.St.__slots__:
            setattr(s, a, getattr(self, a))
        for a in ('env', 'sc', 'c2s', 'rs', 'ad', 'sv', 'src', 'pf', 'pr') + self.ROWS:
            setattr(s, a, dict(getattr(self, a)))
        return s


class Before:
    """The environment and its rows before a call: the slots of its guarantees."""

    def __init__(self, env, re):
        self.env, self.re = env, re


class Wits:
    """A statement's witnesses, consumed in order."""

    def __init__(self, ws):
        self.ws, self.i = ws, 0

    def peek(self, d=0):
        return self.ws[self.i + d] if self.i + d < len(self.ws) else None

    def next(self):
        w = self.peek()
        if w is None:
            raise Unsup('wits')
        self.i += 1
        return w


class Gen:
    """One certificate's walk: its tables' rows and its items by position."""

    def __init__(self, H, sigOf, params, body, keep=None):
        self.H, self.params = H, params
        self.X = C.X(dict(I.POWS), H, sigOf, params)
        self.P = C.Pass(self.X, sigOf, body)
        self.bases = {(): 0}                            # bases tuple -> id
        self.rows = {t: [] for t in TABLES + ('P', 'M', 'QR')}
        self.mix = {}                                   # product row -> its index
        self.arow = {}                                  # guard value -> (A row, a, b, live from, live to)
        self.guards = set()
        self.items = collections.defaultdict(list)      # position -> items
        self.base = {}                                  # value -> its base E row
        self.fcache = {}                                # (fact key, guard) -> (row, live from, live to)
        self.guard = 0                                  # a conditional call's guard plus one, while its needs
        self.ends = []                                  # the arms' ends, in walk order
        self.pending = []                               # a join's items, at the next position
        self.keys = sorted({r[0] for r in H.reads})
        self.tops = []                                  # (position, ends so far) of each top-level statement
        self.depth = 0
        self.opaque = set()                             # values whose monomial no row can hold: no row, never read
        self.fas_pend, self.fas_its = {}, []            # at a return: serial -> (index, kp, i); their items
        self.eq_rows = collections.defaultdict(list)    # value -> [(E row, monomial, live from, live to)]
        self.rview = {}                                 # R row -> its run, where not the walk's (`run`)
        self.eqs = []                                   # (EQ row, a, b, live from, live to): a callee's equations
        self.trow = None                                # at an arm, the selector's base row (kind 13)
        self.keep = keep                                # the `env_def` calls whose rows are kept (`kept`); all if None
        self.ndef = 0                                   # `env_def` calls so far
        self.def_of = {}                                # E row defined by `env_def` -> its call
        self.deps = {}                                  # E row defined by `env_def` -> the E rows its item cites
        self.cited = set()                              # E rows cited by the other items
        self.dep = None                                 # inside `env_def`: the E rows its item cites

    # -- encoding
    def cell(self, c):
        """A monomial's cell: its bases' id times `2^32` plus its offset."""
        if not 0 <= c[1] < M32:
            raise Unsup('offset', c)
        if not all(b < M21 and 0 < e < 2048 for b, e in c[0]):
            raise Unsup('base', c)
        return self.bid(c) * M32 + c[1]

    def bid(self, c):
        """The id of a monomial's bases."""
        return self.bases.setdefault(tuple(c[0]), len(self.bases))

    def row(self, t, r):
        """Row `r` appended to table `t`: its index."""
        self.rows[t].append(r)
        return len(self.rows[t]) - 1

    def mrow(self, c, a, b, S):
        """The product row `c = a * b^S`, on bases ids."""
        key = (self.bid(c), self.bid(a), self.bid(b), S)
        if key not in self.mix:
            self.mix[key] = self.row('M', key)
        return self.mix[key]

    def emit(self, q, **f):
        self.items[q].append(item(p=q, **f))

    # -- environment rows
    def erow(self, st, v, q, env=None):
        """`v`'s `E` row at `q`: its own, or its base's; `env` the environment it is read in (an atom's operands: the
        one before it)."""
        if v in (st.env if env is None else env):
            if v in self.opaque:
                raise Unsup('opaque', v)
            if v not in st.re:
                raise Unsup('env-norow', v)
            return self.cite(st.re[v])
        return self.cite(self.brow(v, q))

    def cite(self, r):
        """The E row `r`, cited by the item being built (`env_def`'s, else another)."""
        if self.dep is None:
            self.cited.add(r)
        else:
            self.dep.append(r)
        return r

    def kept(self):
        """The `env_def` calls whose rows an item cites, directly or through rows `env_def` defines."""
        need, todo = set(), list(self.cited)
        while todo:
            r = todo.pop()
            if r not in need:
                need.add(r)
                todo += self.deps.get(r, ())
        return {n for r, n in self.def_of.items() if r in need}

    @staticmethod
    def encodable(m):
        """A monomial a row can hold: exponents below `2^11`, offset below `2^32`."""
        return 0 <= m[1] < M32 and all(b < M21 and 0 < e < 2048 for b, e in m[0])

    def brow(self, v, q):
        """`v`'s base row (kind 13 at `q` when new); at an arm of the selector `v` (`heapc.SEL`), its word's (kind 10,
        `lv = 1`, from the entry: `factSc` at the root)."""
        if v not in self.base:
            if C.SEL is not None and v == C.SEL[0]:
                if q != 0:
                    raise Unsup('sel-word')
                sc = scope(0, self.n, 0)
                self.base[v] = self.row('E', (v, C.SEL[1], sc))
                self.emit(q, kind=K.CONST, lv=1, r1=self.base[v], J=v, c=C.SEL[1], X=sc)
                return self.base[v]
            self.base[v] = self.row('E', (v, self.cell(C.baseC(v)), FULL))
            self.emit(q, kind=K.BASE, r1=self.base[v])
        return self.base[v]

    def edef(self, st, v, m, q, ctx):
        st.re[v] = self.row('E', (v, self.cell(m), def_scope(q, ctx)))
        return st.re[v]

    def side(self, st, ix, q, wide=False):
        """An index as a side (`sideR`): `(row, value)` of a constant (below `2^21` unless `wide`), a value or a
        monomial."""
        if ix[0] == 'num':
            if ix[1] >= M21 and not wide:
                raise Unsup('side-num')
            return NONE, ix[1]
        if ix[0] == 'val':
            return self.erow(st, ix[1], q), ix[1]
        return MONO, 0

    # -- facts
    def cached(self, key, q):
        """A fact row of `key` live at `q`, unguarded or under the current guard."""
        for gd in {0, self.guard}:
            hit = self.fcache.get((key, gd))
            if hit and hit[1] <= q < hit[2]:
                return hit[0]
        return None

    def fact(self, st, a, b, q, ctx, res):
        """The row of the order fact `a < b` (kind 11): from a termination fact, a residual or the path."""
        hit = self.cached((a, b), q)
        if hit is not None:
            return hit
        X, env = self.X, st.env
        f = dict(kind=K.FACT, r1=len(self.rows['F']), X=scope(q, ctx[0], ctx[2]))
        just = next(((0, i, ia, ib) for i, (ia, ib) in enumerate(X.sig.term)
                     if (C.idxF(env, ia), C.idxF(env, ib)) == (a, b)), None)
        if just is None:
            for i in res:
                r = X.resAt(i)
                if r is not None and r[0] == 'lt' and (C.idxF(env, r[1]), C.idxF(env, r[2])) == (a, b):
                    just = (1, i, r[1], r[2])
                    break
        if just is not None:
            lv, i, ia, ib = just
            (r3, c), (r4, J) = self.side(st, ia, q, True), self.side(st, ib, q, True)
            f.update(lv=lv, r2=i, r3=r3, c=c, r4=r4, J=J)
        else:
            just = self.path_fact(st, a, b, q)
            if just is None:
                raise Unsup('fact-just', a, b)
            f.update(just)
        r = self.row('F', (self.cell(a), self.cell(b), f['X'], 2 * self.guard))
        self.emit(q, Y=self.guard, **f)
        self.fcache[((a, b), self.guard)] = (r, q, ctx[0])
        return r

    def root_facts(self):
        """At an arm `r` of the selector `x` (`heapc.SEL`), the root's facts on `x`'s base (`pathFact`, `hv` 0, 1)."""
        if C.SEL is None:
            return []
        x, j = C.SEL
        return C.expFacts(C.mono0(x), j)

    def path_fact(self, st, a, b, q):
        """A path fact (`lv = 2`, `pathFact`): `a < b` from an arm `j` of a selector on the path; at an arm of the
        selector, also of its base (`root_facts`, its kind 13 row)."""
        env = st.env
        if C.SEL is not None and (a, b) in self.root_facts():
            x, j = C.SEL
            if self.trow is None:
                self.trow = self.row('E', (x, self.cell(C.mono0(x)), FULL))
                self.emit(q, kind=K.BASE, r1=self.trow)
            return dict(lv=2, r3=self.trow, c=x, J=j, hv=0 if a[0] == () else 1)
        for cnd in self.X.path:
            if cnd[0] != 'arm':
                continue
            x, j = cnd[1], cnd[2]
            mx = C.idxF(env, ('val', x))
            cands = [(0, (((), j - 1), mx)) if j > 0 else None, (1, (mx, ((), j + 1)))]
            if len(mx[0]) == 1 and mx[0][0][1] == 1 and mx[1] <= j:
                bb, t = C.baseC(mx[0][0][0]), mx[1]
                cands += [(2, (((), j - t - 1), bb)) if j > t else None, (3, (bb, ((), j - t + 1)))]
            for cd in cands:
                if cd and cd[1] == (a, b):
                    return dict(lv=2, r3=self.erow(st, x, q), c=x, J=j, hv=cd[0])
        return None

    def efact(self, st, m, q, ctx, res):
        """The row of the exponent fact of the cell `m` (kind 11, `lv = 4`): a side of a termination fact or of a
        residual `lt`."""
        hit = self.cached(('exp', m), q)
        if hit is not None:
            return hit
        X, env = self.X, st.env
        just = next(((i, h, ix) for i, sides in enumerate(X.sig.term) for h, ix in enumerate(sides)
                     if C.idxF(env, ix) == m), None)
        for i in res:
            r = X.resAt(i)
            if just is None and r is not None and r[0] == 'lt':
                just = next(((i, 2 + h, ix) for h, ix in enumerate(r[1:3]) if C.idxF(env, ix) == m), None)
        if just is None:
            raise Unsup('exp-just')
        i, hv, ix = just
        r3, c = self.side(st, ix, q)
        sc = scope(q, ctx[0], ctx[2])
        row = self.row('F', (self.cell(m), 0, sc, 1 + 2 * self.guard))
        self.emit(q, kind=K.FACT, r1=row, lv=4, hv=hv, r2=i, r3=r3, c=c, X=sc, Y=self.guard)
        self.fcache[(('exp', m), self.guard)] = (row, q, ctx[0])
        return row

    # -- witnesses
    def wit(self, st, c, w, q, ctx):
        """The items of the witness `w` of the read `c` (its facts and bases emitted first)."""
        out = []
        self._wit(st, c, w, q, ctx, out)
        return out

    def _wit(self, st, c, w, q, ctx, out):
        k, X, cc = w[0], self.X, self.cell(c)
        if k == 'ev':
            ref = st.rw.get(w[1])
            if ref is None and w[1] in self.fas_pend:
                ref = self.fas_row(st, w[1], c, q, ctx)
            if ref is None:
                raise Unsup('ev-norow')
            # an event, or a hint's point: its run
            out.append(dict(kind=K.EV if ref[0] == 'W' else K.RUN_C, r1=ref[1], c=cc))
        elif k == 'pre':
            out.append(dict(kind=K.PRE, r1=w[1], c=cc))
        elif k == 'perm':
            rs = X.resAt(w[1])
            if rs is None or rs[0] != 'subP' or rs[1] != c or len(rs[2]) != len(w[2]):
                raise Unsup('perm')
            out.append(dict(kind=K.PERM, r2=w[1], c=cc, Y=self.guard))
            for c2, n in zip(rs[2], w[2]):
                self._wit(st, c2, ('ev', n), q, ctx, out)
        elif k == 'pf':
            P, r = st.pf.get(w[1]), st.rpf.get(w[1])
            v = c[0][0][0] if len(c[0]) == 1 and c[0][0][1] == 1 else None
            a, wr = st.src.get(v), st.rsrc.get(v)
            if P is None or r is None or a is None or wr is None or a != P[0] or c[1] not in P[1] or \
                    c[1] >= self.rows['PF'][r][1]:
                raise Unsup('pf')
            out.append(dict(kind=K.PFR, hv=1, r1=r, r2=wr, c=cc, Y=pk(v) + 1))
        elif k == 'pfr':
            P, qr = st.pr.get(w[1]), st.rq.get(w[1])
            v = c[0][0][0] if len(c[0]) == 1 and c[0][0][1] == 1 else None
            a, wr = st.src.get(v), st.rsrc.get(v)
            if P is None or qr is None or a is None or wr is None or c[1] not in P[1]:
                raise Unsup('pfr')
            if c[1] < self.rows['Q'][qr][4]:
                hv = 0
            elif qr < len(self.rows['QR']) and self.rows['QR'][qr][0] <= c[1] < self.rows['QR'][qr][1]:
                hv = 2
            else:
                raise Unsup('pfr')
            out.append(dict(kind=K.PFR, hv=hv, r1=qr, r2=wr, c=cc, Y=pk(v) + 1))
            out.append(self.member(st, a, P[0], qr, w[2], q, ctx, 1))
        elif k in ('prep', 'prep2'):
            self.prep(st, c, w, q, ctx, out)
        elif k == 'app':
            self.app(st, c, w, q, ctx, out)
        elif k == 'der':
            self.der(st, c, w, q, ctx, out)
        elif k == 'run':
            R, r = st.rs.get(w[1]), st.rr.get(w[1])
            if r is None:
                raise Unsup('run-norow')
            m = self.member(st, c, R, r, w[2], q, ctx, 0, False)
            if m is None:
                m = self.sub(st, c, R, r, w[2], q)
            out.append(m)
        elif k == 'evs':
            # the points `Q·g^t`, `t < k`, of events `n..n+k-1`: a heap hint's, whose run row is `(Q, 1, 0, k)`
            n, kk, res = w[1], w[2], w[3]
            refs = {st.rw.get(n + t) for t in range(kk)}
            ref = refs.pop() if len(refs) == 1 else None
            Q = st.sc.get(n)
            if ref is None or ref[0] != 'R' or Q is None:
                raise Unsup('evs')
            R, r = C.evsR(Q, kk), ref[1]
            if self.rows['R'][r][:4] != (self.cell(Q), 1, 0, kk):
                raise Unsup('evs-row')
            m = self.member(st, c, R, r, res, q, ctx, 0, False)
            if m is None:
                m = self.sub(st, c, R, r, res, q)
            out.append(m)
        else:
            raise Unsup('wit:' + k)

    def fas_row(self, st, n, c, q, ctx):
        """The row of the frame run cell at a return of serial `n` (kind 7, `J = 0`), on its first use: its ref."""
        z, kp, i = self.fas_pend.pop(n)
        cv = C.cshift(C.mono(st.env, kp), i)
        if cv != c or kp >= NONE or i >= M20:
            raise Unsup('fas-cell')
        sc = scope(q, ctx[0], ctx[2])
        r = self.row('W', (self.cell(cv), sc, 0))
        st.rw[n] = ('W', r)
        self.fas_its.append(dict(kind=K.LOAD, r1=self.erow(st, kp, q), r2=kp, r3=i, r4=r, c=self.cell(cv), J=0, X=sc,
                                 Z=z))
        return ('W', r)

    def sub(self, st, c, R, r, res, q):
        """Kind 4: `c` in the run of `R[r]` by a residual `sub` on the path."""
        for i in res:
            rs = self.X.resAt(i)
            if rs is not None and rs[0] == 'sub' and rs[1] == c and C.runF(st.env, rs[2]) == R:
                (r3, vl), (r4, vh) = self.side(st, rs[2][2], q), self.side(st, rs[2][3], q)
                return dict(kind=K.SUB, r1=r, r2=i, r3=r3, r4=r4, c=self.cell(c), Y=vl + vh * M21)
        raise Unsup('run-wit')

    def prep(self, st, c, w, q, ctx, out):
        """Kind 31: `c` in a run extended by the point (`prep`) or the two points (`prep2`) before it, their
        witnesses next."""
        two = w[0] == 'prep2'
        R, r, res = st.rs.get(w[1]), st.rr.get(w[1]), w[-1]
        if R is None or r is None:
            raise Unsup('run-norow')
        F = self.X.facts(st.env, res)
        if not (C.prepIdx2 if two else C.prepIdx)(F, R, c):
            raise Unsup('prep')
        base, S, lo, hi = R
        Qc = C.prepQ(R)
        J = C.idxOf(Qc, c, S)

        def exp_row(m):
            return self.exp_row(st, m, F, q, ctx, res)
        if not two and C.hasF(F, J, C.cshift(hi, 1)):
            hv, f2, f4 = 0, self.fact(st, J, C.cshift(hi, 1), q, ctx, res), 0
        else:
            hv, f2, f4 = 2 if two else 1, exp_row(hi), 0 if J == hi else exp_row(J)
        out.append(dict(kind=K.PREP, r1=r, r2=f2, r3=self.mrow(c, Qc, J, S), r4=f4, c=self.cell(c), J=self.cell(J),
                        hv=hv, Y=self.guard))
        self._wit(st, Qc, w[2], q, ctx, out)
        if two:
            self._wit(st, base, w[3], q, ctx, out)

    def app(self, st, c, w, q, ctx, out):
        """Kind 31, `hv = 3`: `c` in a run of lower bound `0` extended by the point after it (`app`), that point's
        witness next."""
        R, r, res = st.rs.get(w[1]), st.rr.get(w[1]), w[-1]
        if R is None or r is None:
            raise Unsup('run-norow')
        F = self.X.facts(st.env, res)
        if not C.appIdx(F, R, c) or not R[3][1] + 1 < M32:
            raise Unsup('app')
        base, S, lo, hi = R
        J, X = C.idxOf(base, c, S), C.appQ(R)
        out.append(dict(kind=K.PREP, hv=3, r1=r, r2=self.fact(st, J, C.cshift(hi, 1), q, ctx, res),
                        r3=self.mrow(c, base, J, S), r4=self.mrow(X, base, hi, S), c=self.cell(c), J=self.cell(J),
                        X=self.cell(X), Y=self.guard))
        self._wit(st, X, w[2], q, ctx, out)

    def der(self, st, c, w, q, ctx, out):
        """Kind 3, `hv = 2`: `c` in the run `Q` witnessed next (`der`), by kind 3's membership (`lv` 0 or 1) in `Q`,
        its lower bound a constant, its upper bound the fact's."""
        _, Q, res, ws = w
        base, S, lo, hi = Q
        F = self.X.facts(st.env, res)
        if lo[0] or lo[1] >= M20 or not 0 < S < M20:
            raise Unsup('der')

        def fact_to(k):
            p = next((p for p in F if not p[0][0] and k <= p[0][1] < M32 and p[1] == hi), None)
            return None if p is None else self.fact(st, p[0], p[1], q, ctx, res)
        it = None
        if C.ptConst(F, Q, c):
            r2 = fact_to((c[1] - base[1]) // S)
            it = None if r2 is None else dict(r2=r2)
        if it is None and C.ptBack(F, Q, c):
            k = C.backK(Q, c)
            r2 = fact_to(k - 1 + lo[1])
            it = None if r2 is None else dict(lv=1, r2=r2, J=k, r3=self.mrow(C.cshift(c, S * k), base, hi, S))
        if it is None:
            raise Unsup('der')
        out.append(dict(kind=K.RUN_FC, hv=2, c=self.cell(c), X=self.cell(base), r4=S, Z=lo[1], Y=self.guard, **it))
        cur = Wits(list(ws))
        out.extend(self.run_wits(st, Q, cur.next(), cur, q, ctx))
        if cur.peek() is not None:
            raise Unsup('der')

    def exp_row(self, st, m, F, q, ctx, res):
        """A fact row giving the cell `m` an exponent (`hasExp`): none for a constant, a fact with `m` a side, or an
        exponent fact."""
        if not m[0] and m[1] < M32:
            return 0
        for f in F:
            if m in f and all(x[1] < M32 for x in f):
                return self.fact(st, f[0], f[1], q, ctx, res)
        return self.efact(st, m, q, ctx, res)

    def member(self, st, c, R, r, res, q, ctx, hv, must=True):
        """The cell `c` in the run `R` of row `r` (of `R`, or of `Q` with `hv = 1`): kind 2, 3 or 5."""
        R = self.rview.get(r, R) if hv == 0 else R
        F = self.X.facts(st.env, res) + self.root_facts()
        cc = self.cell(c)
        base, S, lo, hi = R
        if not lo[0] and not hi[0] and C.ptConst([], R, c):
            return dict(kind=K.RUN_C, r1=r, c=cc, hv=hv)
        if C.ptConst(F, R, c) and not lo[0]:
            kk = (c[1] - base[1]) // S
            for p in F:
                if not p[0][0] and kk <= p[0][1] < M32 and p[1] == hi:
                    return dict(kind=K.RUN_FC, r1=r, r2=self.fact(st, p[0], p[1], q, ctx, res), c=cc, hv=hv,
                                Y=self.guard)
        if C.ptBack(F, R, c):
            k = C.backK(R, c)
            for p in F:
                if not p[0][0] and k - 1 + lo[1] <= p[0][1] < M32 and p[1] == hi:
                    return dict(kind=K.RUN_FC, lv=1, r1=r, r2=self.fact(st, p[0], p[1], q, ctx, res), J=k, c=cc,
                                hv=hv, r3=self.mrow(C.cshift(c, S * k), base, hi, S), Y=self.guard)
        J = C.idxOf(base, c, S)
        for JJ in ([lo] if c == C.cmul(base, C.cpow(lo, S)) else []) + [J]:
            if c == C.cmul(base, C.cpow(JJ, S)) and C.hasF(F, JJ, hi):
                f4 = 0
                if not (lo == ((), 0) or lo == JJ):
                    if not C.hasF(F, lo, C.cshift(JJ, 1)):
                        continue
                    f4 = self.fact(st, lo, C.cshift(JJ, 1), q, ctx, res)
                return dict(kind=K.IDX, r1=r, r2=self.fact(st, JJ, hi, q, ctx, res), r3=self.mrow(c, base, JJ, S),
                            r4=f4, c=cc, J=self.cell(JJ), hv=hv, Y=self.guard)
        if must:
            raise Unsup('member')
        return None

    # -- atoms
    def atom(self, st, a, q, ctx):
        k = a[0]
        before = dict(st.env)
        n0, nr0 = st.n, st.nr
        gwd = None
        if k == 'load':
            gwd = self.load(st, a, q, ctx, n0)
        elif k == 'hint' and C.hint_heap(a[1]) is not None:
            p, off, n = C.hint_heap(a[1])
            sc = def_scope(q, ctx)
            rr = self.row('R', (self.cell(C.cshift(C.mono(st.env, p), off)), 1, 0, n, sc))
            self.emit(q, kind=K.HINT, r1=rr, r2=self.ptr_row(st, p), r3=off, c=p, J=n, X=sc)
            self.P.atom(st, a)
            if st.nr > nr0:
                st.rr[nr0] = rr
            for s in range(n0, st.n):
                st.rw[s] = ('R', rr)
        elif k == 'hint' and a[1][0] == 'log2Ceil' and a[1][1][0] == 'heap':
            h = a[1]
            _, p, off, ln = h[1]
            m, pr = C.mono(st.env, p), self.ptr_row(st, p)
            for j in range(min(h[2], ln)):
                c = C.cshift(m, off + j)
                wi = self.wit(st, c, self.H.reads[(h[4], p, off + j)], q, ctx)
                self.emit(q, kind=K.LOAD, r1=pr, r2=p, r3=off + j, r4=NONE, c=self.cell(c), J=1)
                for f in wi:
                    self.emit(q, **f)
            self.P.atom(st, a)
        elif k == 'add':
            d, x, y = a[1:]
            if d in self.guards and d not in self.arow:
                sc = def_scope(q, ctx)
                r = self.row('A', (pk(d, x, y), sc))
                self.arow[d] = (r, x, y, q + 1, ctx[0])
                self.emit(q, kind=K.ADD, r1=r, c=pk(d, x, y), X=sc)
            self.P.atom(st, a)
        else:
            self.P.atom(st, a)
        if k == 'mul' and a[1] in self.X.eqk and a[1] in before:
            self.eq_row(st, a, before, q, ctx)
        if k in ('copy', 'assertEq') and a[1] in self.X.eqk and a[1] in before and a[2] in before:
            self.eq_copy(st, a, before, q, ctx)
        for v, m in st.env.items():
            if v not in before and v != gwd:
                if self.encodable(m):
                    self.env_def(st, a, v, m, before, q, ctx)
                else:
                    self.opaque.add(v)

    def eq_copy(self, st, a, before, q, ctx):
        """A listed `copy` or `assertEq` of `x` and `y` both with monomials (`HCert.eqs`): a second row of `y`, of `x`'s
        cell (kind 9)."""
        x, y = a[1], a[2]
        m = C.mono(before, x)
        if x in self.opaque or y in self.opaque or not self.encodable(m):
            return
        rx = self.erow(st, x, q, before)
        sc = def_scope(q, ctx)
        r = self.row('E', (y, self.cell(m), sc))
        self.eq_rows[y].append((r, m, q + 1, ctx[0]))
        self.emit(q, kind=K.COPY, r1=r, r2=rx, c=pk(y, x), X=sc)

    def eq_row(self, st, a, before, q, ctx):
        """A listed `mul d x y` whose `d` has a monomial (`HCert.eqs`): a second row of `d`, of `x`'s times `y`'s (kind
        8), for the equations at return."""
        d, x, y = a[1:]
        m = C.cmul(C.mono(before, x), C.mono(before, y))
        if not self.encodable(m) or x in self.opaque or y in self.opaque:
            return
        rx, ry = self.erow(st, x, q, before), self.erow(st, y, q, before)
        sc = def_scope(q, ctx)
        r = self.row('E', (d, self.cell(m), sc))
        self.eq_rows[d].append((r, m, q + 1, ctx[0]))
        self.emit(q, kind=K.MUL, r1=r, r2=rx, r3=ry, r4=self.mrow(m, C.mono(before, x), C.mono(before, y), 1),
                  c=pk(d, x, y), X=sc)

    def ptr_row(self, st, p):
        """The pointer `p`'s `E` row, or `NONE` (its base)."""
        if p not in st.env:
            return NONE
        if p not in st.re:
            raise Unsup('ptr-norow')
        return self.cite(st.re[p])

    def load(self, st, a, q, ctx, n0):
        """Kind 7 of `load d p off`: a read (its witness next) or not (`notRead`); its `W` row; a read of an own
        parameter word naming a ghost (`hv = 2`) or taking the word stored at its cell (`hv = 3`, `d` listed in
        `HCert.hvs`, the stored word's value's cell) also `d`'s `E` row: `d`, then, else `None`."""
        d, p, off = a[1:]
        c = C.cshift(C.mono(st.env, p), off)
        w = self.H.reads.get((d, p, off))
        pr = self.ptr_row(st, p)
        pk(d)
        sc = def_scope(q, ctx)
        wr = self.row('W', (self.cell(c), sc, d + 1))
        wi = self.wit(st, c, w, q, ctx) if w is not None else None
        zk = bisect.bisect_left(self.keys, d)
        gw = [(z, j) for z, (cg, j) in enumerate(getattr(self.H.sig, 'gw', ())) if cg == c] if d not in st.env else []
        if gw:
            if w is None:
                raise Unsup('gw-noread')
            z, j = gw[0]
            er = self.edef(st, d, C.baseC(C.GB + j), q, ctx)
            self.emit(q, kind=K.LOAD, r1=pr, r2=p, r3=off, r4=wr, c=self.cell(c), J=1, Y=d + 1, X=sc, Z=z, hv=2, Vl=er,
                      Vh=j)
        elif w is not None and w[0] == 'ev' and d in self.X.hv:
            # the word stored at the cell (`hvDef`): an earlier load's, of value `u`
            ref = st.rw.get(w[1])
            if ref is None or ref[0] != 'W' or not self.rows['W'][ref[1]][2]:
                raise Unsup('hv')
            u = self.rows['W'][ref[1]][2] - 1
            m = C.mono(st.env, u)
            ez = self.erow(st, u, q)
            er = self.edef(st, d, m, q, ctx)
            self.emit(q, kind=K.LOAD, r1=pr, r2=p, r3=off, r4=wr, c=self.cell(c), J=1, Y=d + 1, X=sc, Z=ez, hv=3,
                      Vl=er, Vh=ref[1])
        else:
            self.emit(q, kind=K.LOAD, r1=pr, r2=p, r3=off, r4=wr, c=self.cell(c), J=1 if w is not None else 0,
                      Y=d + 1, X=sc, Z=0 if w is not None else zk,
                      hv=1 if w is None and zk < len(self.keys) and self.keys[zk] == d else 0)
        for f in wi or ():
            self.emit(q, **f)
        fresh = d not in st.src
        self.P.atom(st, a)
        stored = w is not None and w[0] == 'ev' and d in self.X.hv and not gw
        if stored and st.env.get(d) != m:
            raise Unsup('hv')
        st.rw[n0] = ('W', wr)
        if fresh:
            st.rsrc[d] = wr
        return d if gw or stored else None

    def env_def(self, st, a, v, m, before, q, ctx):
        """The item of the value `v` the atom `a` defines, of monomial `m`, unless no item cites its row (`keep`)."""
        n = self.ndef
        self.ndef += 1
        if self.keep is not None and n not in self.keep:
            return
        self.dep = []
        try:
            self.env_item(st, a, v, m, before, q, ctx)
        finally:
            dep, self.dep = self.dep, None
        self.def_of[st.re[v]] = n
        self.deps[st.re[v]] = dep

    def env_item(self, st, a, v, m, before, q, ctx):
        k, sc = a[0], def_scope(q, ctx)
        if k == 'mul':
            d, x, y = a[1:]
            if v == d:
                rx, ry = self.erow(st, x, q, before), self.erow(st, y, q, before)
                r = self.edef(st, v, m, q, ctx)
                self.emit(q, kind=K.MUL, r1=r, r2=rx, r3=ry, r4=self.mrow(m, C.mono(before, x), C.mono(before, y), 1),
                          c=pk(d, x, y), X=sc)
            else:
                other = y if v == x else x
                rd, ro = self.erow(st, d, q, before), self.erow(st, other, q, before)
                r = self.edef(st, v, m, q, ctx)
                self.emit(q, kind=K.DIV, r1=r, r2=rd, r3=ro, c=pk(v, d, other), X=sc)
        elif k in ('copy', 'assertEq'):
            o = a[2] if v == a[1] else a[1]
            ro = self.erow(st, o, q, before)
            r = self.edef(st, v, m, q, ctx)
            self.emit(q, kind=K.COPY, r1=r, r2=ro, c=pk(v) + o * M21, X=sc)
        elif k == 'const':
            self.emit(q, kind=K.CONST, r1=self.edef(st, v, m, q, ctx), c=m[1], J=v, X=sc)
        else:
            raise Unsup('env:' + k)

    # -- signatures at a site
    def sref(self, st, sl, cc, q):
        """A signature cell at the slots `sl` (`b -> (value, offset)`): `(lv, row, value, offset, factors)` of kinds
        7, 12, 20, 22 and 28; a product (`lv = 2`) its factors' items (kind 23)."""
        if not cc[0]:
            return 1, NONE, 0, cc[1], []
        if len(cc[0]) == 1 and cc[0][0][1] == 1:
            r = sl(cc[0][0][0])
            if r is None:
                raise Unsup('sig-slot')
            v, o = r
            return 0, self.ptr_row(st, v), v, cc[1] + o, []
        if not cc[1] < M32:
            raise Unsup('offset')
        acc, facs = ((), cc[1]), []
        for b, e in cc[0]:
            r = sl(b)
            if r is None:
                raise Unsup('sig-slot')
            v, o = r
            w = C.mono(st.env, v)
            new = C.cmul(acc, C.cpow(C.cshift(w, o), e))
            facs.append(dict(kind=K.FAC, r1=self.erow(st, v, q), r2=self.mrow(new, acc, w, e), J=self.cell(acc),
                             c=self.cell(new), X=o, Z=e, Y=v))
            acc = new
        return 2, NONE, 0, 0, facs

    def sidx(self, st, sl, i, q):
        """A signature run's bound at the slots (`sigIdx`): its row, value and offset."""
        if i[0] == 'num':
            if i[1] >= M21:
                raise Unsup('sig-num')
            return NONE, i[1], 0
        b, off = (i[1], 0) if i[0] == 'val' else \
            ((i[1][0][0][0], i[1][1]) if len(i[1][0]) == 1 and i[1][0][0][1] == 1 else (None, 0))
        r = sl(b) if b is not None else None
        if r is None:
            raise Unsup('sig-mono')
        return self.erow(st, r[0], q), r[0], off + r[1]

    def srun(self, st, sl, r, Q, q, lv, Z=0, hv=0):
        """Kind 19 of the signature run `r` at the slots, `Q` at the site, then its base's factors."""
        lvb, rb, vb, ob, facs = self.sref(st, sl, r[0], q)
        if lvb == 1:
            raise Unsup('sig-const-base')
        rl, vl, ol = self.sidx(st, sl, r[2], q)
        rh, vh, oh = self.sidx(st, sl, r[3], q)
        return [dict(kind=K.IRUN, r1=rb, r2=rl, r3=rh, r4=ob, c=self.cell(Q[0]), J=self.cell(Q[2]), X=self.cell(Q[3]),
                     Y=vb + vl * M21 + vh * M21 * M21, lv=lv, Z=Z, hv=hv + (1 if lvb == 2 else 0), Vl=ol, Vh=oh)] + facs

    def run_wits(self, st, Q, w, ws, q, ctx):
        """The witness items of the run `Q`, its first witness `w`, the others from the cursor `ws` (`runOkD`,
        `runOk`): inside a run in scope (kind 6) or a derived run (kind 18, `lv = 1`), split at a symbolic index
        (`lv = 2`), merged from residues (`lv = 3`), met point by point (kind 27) or empty (kind 27, or `lv = 1` by
        one word)."""
        k, cell = w[0], self.cell
        if k == 'run':
            r = st.rr.get(w[1])
            if r is None:
                raise Unsup('run-norow')
            R = st.rs.get(w[1])
            try:
                return [self.cov(st, Q, R, r, w[2], q, ctx)]
            except Unsup as e:
                if e.args[0] not in ('rebase', 'cov'):
                    raise
            if r in self.rview and C.constR(Q) and C.emptyR(Q):
                # an entry run over the selector, at its base: empty at the arm, met point by point
                return [self.pts(Q)]
            R2 = C.shiftR(Q, R)
            if R2 is not None and Q[3] == R[3]:
                t = (R[0][1] - Q[0][1]) // Q[1]
                if t < M20 and R[2][1] < M32:
                    return [dict(kind=K.PERM, lv=5, c=self.cell(R[0]), J=self.cell(R[2]), X=self.cell(Q[3]), Z=t),
                            self.cov(st, R, R, r, w[2], q, ctx)]
            return [self.derived(st, Q, R, w[2]), self.cov(st, R, R, r, w[2], q, ctx)]
        if k == 'drv':
            _, R, res = w
            return [self.derived(st, Q, R, res)] + self.run_wits(st, R, ws.next(), ws, q, ctx)
        if k == 'catM':
            _, kk, h, res = w
            kh = C.cmul(kk, h)
            eq = None if kh == Q[3] else self.one_word(st, q, Q[3], kh)
            er = None if kh == Q[3] or eq is not None else self.eq_of(q, kh, Q[3])
            if kh != Q[3] and eq is None and er is None:
                raise Unsup('catM')
            F = self.X.facts(st.env, res)
            c2 = C.cmul(Q[0], C.cpow(kk, Q[1]))
            it = dict(kind=K.PERM, lv=2, J=cell(kk), X=cell(h), c=cell(c2), r1=self.mrow(kh, kk, h, 1),
                      r3=self.mrow(c2, Q[0], kk, Q[1]), r2=self.exp_row(st, kk, F, q, ctx, res),
                      r4=self.exp_row(st, h, F, q, ctx, res), Y=self.guard)
            if eq is not None:
                it.update(hv=1, Vl=eq[1], Vh=eq[2])
            elif er is not None:
                it.update(hv=2, Vl=er)
            first = self.run_wits(st, (Q[0], Q[1], Q[2], kk), ws.next(), ws, q, ctx)
            return [it] + first + self.run_wits(st, (c2, Q[1], ((), 0), h), ws.next(), ws, q, ctx)
        if k == 'cat':
            kk = w[1]
            if kk >= M32:
                raise Unsup('cat')
            first = self.run_wits(st, (Q[0], Q[1], Q[2], ((), kk)), ws.next(), ws, q, ctx)
            return [dict(kind=K.PERM, lv=4, J=kk)] + first + \
                self.run_wits(st, (Q[0], Q[1], ((), kk), Q[3]), ws.next(), ws, q, ctx)
        if k in ('mrg', 'mrgE'):
            S, res, lo, hi = w[1], w[-1], Q[2], Q[3]
            rt = C.rootC(hi, S) if k == 'mrg' else w[2]
            if not (0 < S < M20 and not lo[0] and lo[1] < M32 and lo[1] % S == 0 and C.cpow(rt, S) == hi):
                raise Unsup('mrg')
            F = self.X.facts(st.env, res)
            out = [dict(kind=K.PERM, lv=3, Z=S, J=cell(rt), r1=self.mrow(hi, ((), 0), rt, S),
                        r2=self.exp_row(st, rt, F, q, ctx, res), Y=self.guard)]
            for i in range(S):
                part = (C.cshift(Q[0], Q[1] * i), Q[1] * S, ((), lo[1] // S), rt)
                out += self.run_wits(st, part, ws.next(), ws, q, ctx)
            return out
        if k == 'pts' and C.constR(Q):
            out = [self.pts(Q)]
            for t in range(Q[2][1], Q[3][1]):
                out += self.wit(st, C.cshift(Q[0], Q[1] * t), ws.next(), q, ctx)
            return out
        if k == 'empty':
            return [self.pts(Q)] if C.constR(Q) and C.emptyR(Q) else [self.empty_run(st, Q, q)]
        raise Unsup('rwit:' + k)

    def derived(self, st, Q, R, res):
        """Kind 18, `lv = 1`: `Q` inside the run `R` by a residual `subR` on the path, its bounds constants, values'
        bases or monomials (`runC`)."""
        def idx(m, i):
            return (m == ((), i[1]) and i[1] < M32 if i[0] == 'num' else
                    m == C.baseC(i[1]) if i[0] == 'val' else m == i[1])

        def run_is(P, r):
            return P[0] == r[0] and P[1] == r[1] and idx(P[2], r[2]) and idx(P[3], r[3])
        for i in res:
            rs = self.X.resAt(i)
            if rs is not None and rs[0] == 'subR' and run_is(Q, rs[1]) and run_is(R, rs[2]):
                return dict(kind=K.PERM, lv=1, r2=i, c=self.cell(R[0]), r3=R[1], J=self.cell(R[2]),
                            X=self.cell(R[3]), Y=self.guard)
        raise Unsup('subR')

    def one_word(self, st, q, a, b):
        """A value with rows live at `q` of the monomials `a` and `b`: `(value, a's row, b's row)`, or `None`."""
        vs = set(self.eq_rows) | {v for v in st.re if v not in self.opaque}
        vs |= {m[0][0][0] for m in (a, b) if len(m[0]) == 1 and m[0][0][1] == 1 and m[1] == 0}
        for v in sorted(vs):
            rows = [(r, m) for r, m, lo, hi in self.eq_rows.get(v, ()) if lo <= q < hi]
            if v in st.env and v not in self.opaque and v in st.re:
                rows.append((st.re[v], st.env[v]))
            rows.append((None, C.baseC(v)))
            ra = [r for r, m in rows if m == a]
            rb = [r for r, m in rows if m == b]
            if ra and rb:
                return (v,) + tuple(self.cite(self.brow(v, q) if r is None else r) for r in (ra[0], rb[0]))
        return None

    def eq_of(self, q, a, b):
        """An `EQ` row live at `q` of the monomials `a` and `b`, either way (`isEq`), or `None`."""
        return next((r for r, x, y, lo, hi in self.eqs if lo <= q < hi and {x, y} == {a, b}), None)

    def empty_run(self, st, Q, q):
        """Kind 27, `lv = 1`: `Q`'s bounds the cells of two live rows of one value."""
        eq = self.one_word(st, q, Q[3], Q[2])
        if eq is None:
            raise Unsup('empty')
        return dict(kind=K.PTS, lv=1, r1=eq[1], r2=eq[2], Y=eq[0], c=self.cell(Q[0]), r3=Q[1], J=self.cell(Q[2]),
                    X=self.cell(Q[3]))

    def cov(self, st, Q, R, r, res, q, ctx, kind=K.COV):
        """Kind 6 (or 26): the run `Q` inside `R` of row `r`, by its bounds (HeapLoc's coverage bounds)."""
        R = self.rview.get(r, R) if kind == K.COV else R
        F = self.X.facts(st.env, res) + self.root_facts()
        if not (Q[0] == R[0] and Q[1] == R[1]):
            raise Unsup('rebase')
        lv = hv = None
        if Q[2] == R[2]:
            lv = (0, None)
        elif not Q[2][0] and not R[2][0] and R[2][1] <= Q[2][1] < M32:
            lv = (1, None)
        elif Q[2] == C.cshift(R[2], 1) and C.hasF(F, R[2], R[3]):
            lv = (2, (R[2], R[3]))
        if Q[3] == R[3]:
            hv = (0, None)
        elif not Q[3][0] and not R[3][0] and Q[3][1] <= R[3][1] < M32:
            hv = (1, None)
        elif C.hasF(F, Q[3], R[3]):
            hv = (2, (Q[3], R[3]))
        elif 0 < Q[3][1] and C.hasF(F, (Q[3][0], Q[3][1] - 1), R[3]):
            hv = (3, ((Q[3][0], Q[3][1] - 1), R[3]))
        elif C.hasF(F, Q[3], C.cshift(R[3], 1)):
            hv = (4, (Q[3], C.cshift(R[3], 1)))
        elif not Q[3][0] and Q[3][1] < M32:
            hv = next(((5, p) for p in F if not p[0][0] and C.tsub(Q[3][1], 1) <= p[0][1] < M32 and p[1] == R[3]),
                      None)
        if lv is None or hv is None:
            raise Unsup('cov')
        f2 = self.fact(st, *lv[1], q, ctx, res) if lv[1] else 0
        f4 = self.fact(st, *hv[1], q, ctx, res) if hv[1] else 0
        return dict(kind=kind, r1=r, r2=f2, r4=f4, r3=Q[1], c=self.cell(Q[0]), J=self.cell(Q[2]), X=self.cell(Q[3]),
                    lv=lv[0], hv=hv[0], Y=self.guard)

    def pts(self, Q):
        """Kind 27: the run `Q` of constant bounds, met point by point."""
        return dict(kind=K.PTS, c=self.cell(Q[0]), r3=Q[1], J=self.cell(Q[2]), X=self.cell(Q[3]))

    def need(self, st, items, q, ctx, sl, pts, runs, ws, ms, pps=(), prs=(), last=True):
        """The points then runs needed (kind 7 then a witness, kind 19 then a coverage), then the pointer facts
        (kind 12) and pointer runs (kind 19 `lv = 2`, then 26) needed, by the witnesses `ws` (a list, or a cursor) in
        order, all of them if `last`: the cursor after them."""
        ws = ws if isinstance(ws, Wits) else Wits(ws)
        nxt = ws.next
        for cc in pts:
            c = C.instC(ms, cc)
            self.pt_items(st, items, sl, cc, c, q, self.wit(st, c, nxt(), q, ctx))
        for r in runs:
            Q = C.instR(ms, r)
            w = nxt()
            if w[0] in ('pts', 'empty') and C.constR(Q) and (w[0] == 'pts' or C.emptyR(Q)):
                items.extend(self.srun(st, sl, r, Q, q, 0))
                items.append(self.pts(Q))
                if w[0] == 'pts':
                    for t in range(Q[2][1], Q[3][1]):
                        items.extend(self.wit(st, C.cshift(Q[0], Q[1] * t), nxt(), q, ctx))
                continue
            wi = self.run_wits(st, Q, w, ws, q, ctx)
            items.extend(self.srun(st, sl, r, Q, q, 0))
            items.extend(wi)
        for cc, offs in pps:
            self.ptrw(st, items, C.instC(ms, cc), offs, ws, q, ctx, self.sref(st, sl, cc, q))
        for rr, offs in prs:
            self.need_pr(st, items, q, ctx, sl, rr, C.instR(ms, rr), offs, ws)
        if last and ws.peek() is not None:
            raise Unsup('wits-left')
        return ws

    def need_pr(self, st, items, q, ctx, sl, rr, Q, offs, ws, hv=0):
        """The pointer run `rr` needed, `Q` at the site: kind 19 `lv = 2`, then kind 26 by a pointer run, or kind 27
        and each cell's pointer fact."""
        w = ws.next()
        items.extend(self.srun(st, sl, rr, Q, q, 2, hv=hv))
        if w[0] == 'pts' and C.constR(Q):
            items.append(self.pts(Q))
            for t in range(Q[2][1], Q[3][1]):
                self.ptrw(st, items, C.cshift(Q[0], Q[1] * t), offs, ws, q, ctx, None)
            return
        if w[0] != 'pfr':
            raise Unsup('ptrrw:' + w[0])
        r, P, ab = st.rq.get(w[1]), st.pr.get(w[1]), rng_ab(offs)
        if r is None or ab is None:
            raise Unsup('pfr-row')
        a, b = ab
        if a == 0 or b <= self.rows['Q'][r][4]:
            if self.rows['Q'][r][4] < b:
                raise Unsup('pfr-row')
            items.append(dict(self.cov(st, Q, P[0], r, w[2], q, ctx, K.QCOV), Z=b, Vl=a))
        elif r < len(self.rows['QR']) and self.rows['QR'][r][0] <= a and b <= self.rows['QR'][r][1]:
            items.append(dict(self.cov(st, Q, P[0], r, w[2], q, ctx, K.QCOV), Z=b, Vl=a, Vh=1))
        else:
            raise Unsup('pfr-row')

    def ptrw(self, st, items, c, offs, ws, q, ctx, site):
        """The pointer fact needed at the cell `c` with the offsets `offs` (kind 12 and what follows it). `site`: its
        signature cell at the site (`sref`), or `None` for a cell of a pointer run met cell by cell."""
        w = ws.next()
        lv, row, v, off, facs = site if site is not None else (2, 0, 0, 0, [])
        k = rng(offs)
        it = dict(kind=K.PFU, r1=row, r2=v, r3=off, c=self.cell(c), lv=lv, Z=k)
        if w[0] == 'pf':
            r = st.rpf.get(w[1])
            if r is None or self.rows['PF'][r][0] != self.cell(c) or self.rows['PF'][r][1] < k:
                raise Unsup('pf-row')
            items.append(dict(it, r4=r))
            items.extend(facs)
            return
        if w[0] == 'pfr':
            P, r = st.pr.get(w[1]), st.rq.get(w[1])
            if r is None or self.rows['Q'][r][4] < k:
                raise Unsup('pfr-row')
            items.append(dict(it, r4=r, hv=1))
            items.extend(facs)
            items.append(self.member(st, c, P[0], r, w[2], q, ctx, 1))
            return
        if w[0] != 'word':
            raise Unsup('ptrw:' + w[0])
        ref, sv = st.rw.get(w[1]), st.sv.get(w[1])
        if ref is None or ref[0] != 'W' or sv is None or sv[0] != c or self.rows['W'][ref[1]][2] == 0:
            raise Unsup('word-row')
        d = self.rows['W'][ref[1]][2] - 1
        m = C.mono(st.env, d)
        if sv[1] != m:
            raise Unsup('word-gw')
        items.append(dict(it, r4=ref[1], hv=2, Y=d + 1, J=self.cell(m), X=self.erow(st, d, q)))
        items.extend(facs)
        Q = (m, 1, ((), 0), ((), k))
        if ws.peek() == ('pts',) and ws.peek(1) is not None and offs:
            ws.next()
            items.extend(self.run_wits(st, Q, ws.next(), ws, q, ctx))
            return
        items.append(self.pts(Q))
        for o in range(k):
            items.extend(self.wit(st, C.cshift(m, o), ws.next(), q, ctx))

    def pt_items(self, st, items, sl, cc, c, q, wi, hv=0):
        """A signature point at the site (kind 7, `J = 1`), its factors, its witness."""
        lv, row, v, off, facs = self.sref(st, sl, cc, q)
        items.append(dict(kind=K.LOAD, r1=row, r2=v, r3=off, r4=NONE, c=self.cell(c), J=1, lv=lv, hv=hv))
        items.extend(facs)
        items.extend(wi)

    def ghosts(self, G, g, args):
        """A call's ghost monomials (`gargsOf`), one base each, and its precondition slots (`gSlot`)."""
        ga = C.gargsOf(self.H.gargs, g, args)
        if len(ga) != G.ghosts or any(not (len(m[0]) == 1 and m[0][0][1] == 1 and not C.DB <= m[0][0][0] < C.GB)
                                      for m in ga):
            raise Unsup('call-ghost')
        nA = len(args)

        def slot(b):
            if b < nA:
                return args[b], 0
            return (ga[b - nA][0][0][0], ga[b - nA][1]) if b - nA < len(ga) else None
        return ga, slot

    def call(self, st, s, q, ctx):
        _, g, args, rets = s
        G = self.X.sigOf(g)
        ga, gsl = self.ghosts(G, g, args)
        ma = C.monos(st.env, args)
        its = []
        self.need(st, its, q, ctx, gsl, G.pre, G.preR, C.nth(self.H.calls, st.nc), ma + ga, G.preP, G.prePR)
        before = Before(dict(st.env), st.re)
        n0, nr0 = st.n, st.nr
        self.P.call(st, g, args, rets)
        for f in its:
            self.emit(q, **f)
        sc = def_scope(q, ctx)
        nA = len(args)
        arg_slot = lambda b: (args[b], 0) if b < nA else None  # noqa: E731
        # the returned words' monomials, by increasing index
        new = []
        for v, m in st.env.items():
            if v not in before.env:
                z = next((z for z, (j, _) in enumerate(G.retM) if C.nth(rets, j) == v), None)
                if z is None:
                    raise Unsup('env:call')
                new.append((z, v, m))
        for z, v, m in sorted(new):
            lv, row, vs, off, facs = self.sref(before, arg_slot, G.retM[z][1], q)
            self.emit(q, kind=K.IRET, r1=self.edef(st, v, m, q, ctx), r2=row, r3=off, c=self.cell(m), J=v, Y=vs,
                      lv=lv, X=sc, Z=z)
            for f in facs:
                self.emit(q, **f)
        retm = dict(G.retM)

        def call_slot(b):
            """`callSlot`: an argument, or a returned word, through `retM` when it lists it."""
            if b < nA:
                return args[b], 0
            j = b - nA
            if j in retm:
                cc = retm[j]
                return (args[cc[0][0][0]], cc[1]) if len(cc[0]) == 1 and cc[0][0][1] == 1 and cc[0][0][0] < nA \
                    else None
            return (rets[j], 0) if j < len(rets) else None
        ms = ma + C.monos(st.env, rets)
        for k, cc in enumerate(G.post):
            c = C.instC(ms, cc)
            lv, row, v, off, facs = self.sref(before, call_slot, cc, q)
            wr = self.row('W', (self.cell(c), sc, 0))
            self.emit(q, kind=K.LOAD, r1=row, r2=v, r3=off, r4=wr, c=self.cell(c), J=0, lv=lv, X=sc, Z=k)
            for f in facs:
                self.emit(q, **f)
            st.rw[n0 + k] = ('W', wr)
        for k, r in enumerate(G.postR):
            Q = C.instR(ms, r)
            for f in self.srun(before, call_slot, r, Q, q, 1, k):
                self.emit(q, **f)
            st.rr[nr0 + k] = self.rdef(q, Q, sc)
        for k, (cc, offs) in enumerate(G.postP):
            c = C.instC(ms, cc)
            lv, row, v, off, facs = self.sref(before, call_slot, cc, q)
            r = self.row('PF', (self.cell(c), rng_got(offs), sc))
            self.emit(q, kind=K.PFD, r1=row, r2=v, r3=off, r4=r, c=self.cell(c), lv=lv, X=sc, Z=k, J=rng_got(offs))
            for f in facs:
                self.emit(q, **f)
            st.rpf[n0 + len(G.post) + k] = r
        for k, (r, offs) in enumerate(G.postPR):
            Q = C.instR(ms, r)
            for f in self.srun(before, call_slot, r, Q, q, 3, k):
                self.emit(q, **f)
            st.rq[nr0 + len(G.postR) + k] = self.qdef(q, Q, offs, sc)
        for k, (a, b) in enumerate(G.retEq):
            ca = C.instC(ms, a)
            if b[0] or b[1] >= M32 or ca is None:
                continue
            lv, row, v, off, facs = self.sref(before, call_slot, a, q)
            r = self.row('EQ', (self.cell(ca), b[1], sc))
            self.emit(q, kind=K.PFD, hv=1, r1=row, r2=v, r3=off, r4=r, c=self.cell(ca), lv=lv, X=sc, Z=k, J=b[1])
            for f in facs:
                self.emit(q, **f)
            self.eqs.append((r, ca, b, q + 1, ctx[0]))

    def disp(self, st, s, p, ctx):
        """A top-level `dispatch x fs args rets` at `p`, walked as `match_ x` of one call per callee (`HLoc.dispL`):
        arm `j` the call of `fs[j]` at `p + 1 + j`, its preconditions under `arm x j` by the dispatch's witnesses for
        arm `j`, then the guarantees every arm gives (`heapc.py`'s dispatch, `meet`) as rows of each arm, joined after
        the branch; an arm a fact rules out (`armSkip`) dead (kind 18, `lv = 6`), its rows of the joins free (kind 16,
        `hv = 1`). The state after is the dispatch's."""
        _, x, fs, args, rets = s[3]
        n = len(fs)
        X = self.X
        ws = C.nth(self.H.calls, st.nc)
        if ws is None:
            raise Unsup('disp-wits')
        vps, i = C.vpHead(ws)
        if vps:
            raise Unsup('disp-vp')
        abs_, i = C.abHead(ws, i)
        if C.apHead(ws, i)[0]:
            raise Unsup('disp-abp')
        if any(b[1] != 0 or b[4] != 1 or b[3][0] or b[3][1] >= M20 for b in abs_):
            raise Unsup('disp-abx')
        blk_rows = {}                   # block index -> per arm (row, start, end)
        mx = C.mono(st.env, x)
        ma = C.monos(st.env, args)
        post = st.copy()
        self.P.dispatch(post, x, fs, args, rets)
        if any(k not in st.pf for k in post.pf) or any(k not in st.pr for k in post.pr):
            raise Unsup('disp-ptr')
        cells = [(k, post.sc[k]) for k in range(st.n, post.n) if k in post.sc]
        if any(k in post.sv for k, _ in cells):
            # a word stored at a guaranteed cell: a join row has none
            raise Unsup('disp-sv')
        runs = [(k, post.rs[k]) for k in range(st.nr, post.nr - len(abs_)) if k in post.rs]
        vals = sorted((v, m) for v, m in post.env.items() if v not in st.env)
        if any(v not in rets for v, _ in vals):
            raise Unsup('disp-env')
        dead_blk = {}
        sel_rows = {}
        srcs = {('W', k): [] for k, _ in cells}
        srcs.update({('R', k): [] for k, _ in runs})
        # the returned words' monomials are not joined: no `E` row of a value past a dispatch
        vals = []
        srcs.update({('E', v): [] for v, _ in vals})
        for j, g in enumerate(fs):
            q = p + 1 + j
            actx = (q + 1, None, q)
            sc = def_scope(q, actx)
            self.ends.append(q + 1)
            G = X.sigOf(g)
            i2 = C.armSkip(X, st, mx, j, ws, i)
            if i2 is not None:
                res = ws[i][1]
                i = i2

                def dead(j=j, q=q, actx=actx, res=res):
                    F = X.facts(st.env, res)
                    h = next((f[1] for f in F if f[0] == mx and not f[1][0] and f[1][1] <= j), None)
                    if h is None:
                        raise Unsup('disp-dead')
                    fr = self.fact(st, mx, h, q, actx, res)
                    sr = self.row('E', (x, self.cell(((), j)), scope(q, q + 1, q)))
                    self.emit(q, kind=K.CONST, lv=1, r1=sr, J=x, c=j, X=scope(q, q + 1, q))
                    return dict(r2=self.erow(st, x, q), r3=fr, r4=sr)
                d = self.P.under(('arm', x, j), dead)
                self.emit(q, kind=K.PERM, lv=6, **d)
                for k, c in cells:
                    r = self.row('W', (self.cell(c), sc, 0))
                    self.emit(q, kind=K.PERM, lv=7, hv=0, r1=r, X=sc, **d)
                    srcs[('W', k)].append((r, q, q + 1))
                for k, R in runs:
                    r = self.row('R', (self.cell(R[0]), R[1], self.cell(R[2]), self.cell(R[3]), sc))
                    self.emit(q, kind=K.PERM, lv=7, hv=1, r1=r, X=sc, **d)
                    srcs[('R', k)].append((r, q, q + 1))
                for t, blk in enumerate(abs_):
                    hiM = C.cshift(mx, blk[3][1])
                    r = self.row('R', (self.cell(blk[0]), blk[2], self.cell(((), 0)), self.cell(hiM), sc))
                    self.emit(q, kind=K.PERM, lv=7, hv=1, r1=r, X=sc, **d)
                    dead_blk.setdefault(t, []).append((r, q, q + 1, None))
                continue
            if abs_:
                sel_rows[j] = self.row('E', (x, self.cell(((), j)), scope(q, q + 1, q)))
                self.emit(q, kind=K.CONST, lv=1, r1=sel_rows[j], J=x, c=j, X=scope(q, q + 1, q))
            sj = C.condSt(mx, j, st.cd, st)
            # the arm's witnesses number the callee's guarantees after an earlier dispatch's arm's on this selector
            # (`condSt`): no row holds the latter, so the arm is walked without them (a witness naming one fails)
            cn, cnr = sj.n, sj.nr
            if (cn, cnr) != (st.n, st.nr):
                sj = st.copy()
            ga, gsl = self.ghosts(G, g, args)
            its = []
            wsj = Wits(ws)
            wsj.i = i
            self.P.under(('arm', x, j), lambda: self.need(sj, its, q, actx, gsl, G.pre, G.preR, wsj, ma + ga,
                                                           G.preP, G.prePR, last=False))
            i = wsj.i
            arm_post, arm_pts = [], []
            for t, blk in enumerate(abs_):
                bq, _, bS, bhi, _ = blk
                d = bhi[1]
                Qj = C.abArmR(j, blk)
                w0 = ws[i] if i < len(ws) else None
                if w0 is not None and w0[0] == 'run' and w0[1] >= cnr and not w0[2]:
                    # the callee's guarantee run `z`, covering the arm's run by constant bounds
                    z = w0[1] - cnr
                    gR = C.instR(ma + C.monos(st.env, rets), G.postR[z]) if z < len(G.postR) else None
                    if gR is None or gR[0] != Qj[0] or gR[1] != Qj[1] or gR[2][0] or gR[3][0] or \
                            gR[2][1] > 0 or gR[3][1] < Qj[3][1]:
                        raise Unsup('disp-ab-post')
                    arm_post.append((t, z, gR))
                    i += 1
                    continue
                serials = [w[1] if w[0] == 'ev' else None for w in ws[i + 1:i + 1 + Qj[3][1]]] \
                    if C.constR(Qj) else []
                if w0 is not None and w0[0] == 'pts' and C.constR(Qj) and Qj[2][1] == 0 and serials and \
                        all(u is not None and u >= cn for u in serials):
                    npts = Qj[3][1]
                    msj0 = ma + C.monos(st.env, rets)
                    zs = []
                    for u in range(npts):
                        c = C.cshift(bq, bS * u)
                        z = next((z for z, cc in enumerate(G.post) if C.instC(msj0, cc) == c), None)
                        if z is None or serials[u] is None or serials[u] < cn:
                            raise Unsup('disp-ab-pts', j, t, u, c, z, serials, cn, ws[i:i + 1 + n])
                        zs.append(z)
                    arm_pts.append((t, zs))
                    i += 1 + npts
                    continue
                ab_its = []

                def wits(Qj=Qj):
                    return self.run_wits(sj, Qj, wsj.next(), wsj, q, actx)
                try:
                    wsj.i = i
                    ab_its = self.P.under(('arm', x, j), wits)
                    i = wsj.i
                except Unsup:
                    # a block an arm does not witness: no row of it after the dispatch
                    blk_rows[t] = None
                    i = C.abArm(X, sj, ma, g, rets, j, [blk], ws, i)
                    continue
                r = self.row('R', (self.cell(bq), bS, self.cell(((), 0)), self.cell(Qj[3]), sc))
                self.emit(q, kind=K.RDEF, hv=1, r1=r, c=self.cell(bq), r3=bS, J=self.cell(((), 0)), X=self.cell(Qj[3]),
                          Y=sc)
                for f in ab_its:
                    self.emit(q, **f)
                if blk_rows.get(t, 0) is not None:
                    blk_rows.setdefault(t, []).append((r, q, q + 1, j))
            for f in its:
                self.emit(q, **f)
            # this arm's rows of the joins: the callee's guarantees and returned words' monomials at the call
            nA = len(args)
            retm = dict(G.retM)
            envj = dict(st.env)
            for z, (jr, cc) in enumerate(G.retM):
                m = C.instC(ma, cc)
                if m is not None and jr < len(rets) and rets[jr] not in envj:
                    envj[rets[jr]] = m
            msj = ma + [C.mono(envj, r) for r in rets]
            before = Before(dict(st.env), st.re)
            arg_slot = lambda b: (args[b], 0) if b < nA else None  # noqa: E731

            def call_slot(b, retm=retm):
                if b < nA:
                    return args[b], 0
                jj = b - nA
                if jj in retm:
                    cc = retm[jj]
                    return (args[cc[0][0][0]], cc[1]) if len(cc[0]) == 1 and cc[0][0][1] == 1 and \
                        cc[0][0][0] < nA else None
                return (rets[jj], 0) if jj < len(rets) else None
            for v, m in vals:
                jr = rets.index(v)
                z = next((z for z, (j2, cc) in enumerate(G.retM) if j2 == jr and C.instC(ma, cc) == m), None)
                if z is None:
                    raise Unsup('disp-retm')
                lv, row, vs, off, facs = self.sref(before, arg_slot, G.retM[z][1], q)
                r = self.row('E', (v, self.cell(m), sc))
                self.emit(q, kind=K.IRET, r1=r, r2=row, r3=off, c=self.cell(m), J=v, Y=vs, lv=lv, X=sc, Z=z)
                for f in facs:
                    self.emit(q, **f)
                srcs[('E', v)].append((r, q, q + 1))
            wpost = []
            for k, c in cells:
                z = next((z for z, cc in enumerate(G.post) if C.instC(msj, cc) == c), None)
                if z is None:
                    raise Unsup('disp-post')
                wpost.append((z, ('W', k)))
            for t, zs in arm_pts:
                wpost += [(z, ('P', t, u)) for u, z in enumerate(zs)]
            if len({z for z, _ in wpost}) != len(wpost):
                raise Unsup('disp-post-dup')
            pts_first = {}
            for z, key in sorted(wpost):
                cc = G.post[z]
                c = C.instC(msj, cc)
                lv, row, v, off, facs = self.sref(before, call_slot, cc, q)
                r = self.row('W', (self.cell(c), sc, 0))
                self.emit(q, kind=K.LOAD, r1=row, r2=v, r3=off, r4=r, c=self.cell(c), J=0, lv=lv, X=sc, Z=z)
                for f in facs:
                    self.emit(q, **f)
                if key[0] == 'W':
                    srcs[key].append((r, q, q + 1))
                else:
                    t, u = key[1], key[2]
                    if u == 0:
                        pts_first[t] = r
                    elif r != pts_first[t] + u:
                        raise Unsup('disp-ab-rows')
            for t, zs in arm_pts:
                if blk_rows.get(t, 0) is not None:
                    blk_rows.setdefault(t, []).append((pts_first[t], q, q + 1, j, len(zs)))
            want = sorted([(next((z for z, rr in enumerate(G.postR) if C.instR(msj, rr) == R), None), ('R', k), R)
                           for k, R in runs] + [(z, ('B', t), gR) for t, z, gR in arm_post],
                          key=lambda u: (-1 if u[0] is None else u[0]))
            for z, key, R in want:
                if z is None:
                    raise Unsup('disp-postR')
                for f in self.srun(before, call_slot, G.postR[z], R, q, 1, z):
                    self.emit(q, **f)
                r = self.rdef(q, R, sc)
                if key[0] == 'R':
                    srcs[key].append((r, q, q + 1))
                elif blk_rows.get(key[1], 0) is not None:
                    blk_rows.setdefault(key[1], []).append((r, q, q + 1, j))
        if i != len(ws):
            raise Unsup('disp-wits-left')
        e, b0 = ctx[0], ctx[2]
        fe = p + 1 + n
        jsc = scope(fe, e, b0)
        for t, blk in enumerate(abs_):
            if blk_rows.get(t) is None:
                continue
            k = post.nr - len(abs_) + t
            Rb = post.rs[k]
            r = self.row('R', (self.cell(Rb[0]), Rb[1], self.cell(Rb[2]), self.cell(Rb[3]), jsc))
            post.rr[k] = r
            its = [dict(kind=K.JOIN, r1=r, lv=1, J=p, X=jsc)]
            for u in sorted(blk_rows[t] + dead_blk.get(t, []), key=lambda u: -u[1]):
                rr, a0, ea, j = u[:4]
                if j is None:
                    its.append(dict(kind=K.SRC, r1=r, r2=rr, lv=1, c=ea + a0 * M20))
                elif len(u) == 4:
                    its.append(dict(kind=K.SRC, hv=1, r1=r, r2=rr, r3=sel_rows[j], r4=self.erow(st, x, p),
                                    lv=1, c=ea + a0 * M20, Z=blk[3][1]))
                else:
                    its.append(dict(kind=K.SRC, hv=2, r1=r, r2=rr, r3=sel_rows[j], r4=self.erow(st, x, p),
                                    lv=1, c=ea + a0 * M20, Z=blk[3][1], Vl=u[4]))
            self.pending.append(its)
        for (tb, key), ss in srcs.items():
            if tb == 'W':
                r = self.row('W', (self.rows['W'][ss[0][0]][0], jsc, 0))
                post.rw[key] = ('W', r)
                lv = 0
            elif tb in ('R', 'B'):
                r = self.row('R', tuple(self.rows['R'][ss[0][0]][:4]) + (jsc,))
                post.rr[key] = r
                lv = 1
            else:
                r = self.row('E', (key, self.rows['E'][ss[0][0]][1], jsc))
                post.re[key] = r
                lv = 2
            self.pending.append([dict(kind=K.JOIN, r1=r, lv=lv, J=p, X=jsc)] +
                                [dict(kind=K.SRC, r1=r, r2=rr, lv=lv, c=ea + a0 * M20) for rr, a0, ea in
                                 reversed(ss)])
        return post, fe

    def rdef(self, q, Q, sc, out=None):
        """Kind 21: the guarantee run `Q`'s `R` row."""
        rr = self.row('R', (self.cell(Q[0]), Q[1], self.cell(Q[2]), self.cell(Q[3]), sc))
        it = dict(kind=K.RDEF, r1=rr, c=self.cell(Q[0]), r3=Q[1], J=self.cell(Q[2]), X=self.cell(Q[3]), Y=sc)
        out.append(it) if out is not None else self.emit(q, **it)
        return rr

    def qdef(self, q, Q, offs, sc, out=None):
        """Kind 29: the guarantee pointer run `Q`'s `Q` row."""
        k = rng_got(offs)
        rr = self.row('Q', (self.cell(Q[0]), Q[1], self.cell(Q[2]), self.cell(Q[3]), k, sc))
        it = dict(kind=K.QD, r1=rr, c=self.cell(Q[0]), r3=Q[1], J=self.cell(Q[2]), X=self.cell(Q[3]), Y=sc, r4=k)
        out.append(it) if out is not None else self.emit(q, **it)
        return rr

    def call_if(self, st, s, q, ctx):
        _, cv, g, args = s
        G = self.X.sigOf(g)
        ga, gsl = self.ghosts(G, g, args)
        ma = C.monos(st.env, args)
        ws = C.nth(self.H.calls, st.nc)
        if any(w[0] == 'keep' for w in ws):
            raise Unsup('keep')
        nA = len(args)
        arg_slot = lambda b: (args[b], 0) if b < nA else None  # noqa: E731
        its = []
        self.guard = pk(cv) + 1
        self.P.under(('nonzero', cv), lambda: self.need(st, its, q, ctx, gsl, G.pre, G.preR, ws, ma + ga, G.preP,
                                                        G.prePR))
        self.guard = 0
        p = st.ad.get(cv)
        qs, prs = C.instAllR(ma, G.postR), C.instPRL(ma, G.postPR)
        full = p is not None and qs is not None and prs is not None
        pushed = [k for k, Q in enumerate(qs) if C.boundsOf(p, Q)] if full else []
        pushed_p = [k for k, P in enumerate(prs) if C.boundsOf(p, P[0])] if full else []
        nr0 = st.nr
        self.P.callIf(st, cv, g, args)
        if pushed or pushed_p:
            ar = self.arow.get(cv)
            if ar is None or not ar[3] <= q < ar[4]:
                raise Unsup('sum-norow')
            r, xa, xb = ar[:3]
            if (C.mono(st.env, xa), C.mono(st.env, xb)) != p:
                raise Unsup('sum-mono')
            its.append(dict(kind=K.SUM, r1=r, r2=self.erow(st, xa, q), r3=self.erow(st, xb, q), c=pk(cv, xa, xb),
                            J=self.cell(C.mono(st.env, xa)), X=self.cell(C.mono(st.env, xb))))
            sc = def_scope(q, ctx)
            for i, k in enumerate(pushed):
                its.extend(self.srun(st, arg_slot, G.postR[k], qs[k], q, 1, k))
                st.rr[nr0 + i] = self.rdef(q, qs[k], sc, its)
            for i, k in enumerate(pushed_p):
                Q, offs = prs[k]
                its.extend(self.srun(st, arg_slot, G.postPR[k][0], Q, q, 3, k))
                st.rq[nr0 + len(pushed) + i] = self.qdef(q, Q, offs, sc, its)
        for f in its:
            self.emit(q, **f)

    def ret(self, st, s, q, ctx):
        vs = s[1]
        G = self.H.sig
        if G.postV or G.postQ:
            raise Unsup('ret-features')
        if G.term:
            if self.H.fas or G.postN or G.postRN or G.retEq:
                raise Unsup('ret-features')
            return self.loop_ret(st, q, ctx)
        m = len(self.params)
        ms = C.monos(st.env, list(range(m))) + C.monos(st.env, vs)
        ret_slot = lambda b: (b, 0) if b < m else ((vs[b - m], 0) if b - m < len(vs) else None)  # noqa: E731
        its = []
        self.fas_pend = {st.n + z: (z, kp, i) for z, (kp, i) in enumerate(self.H.fas)}
        self.fas_its = []
        ws = self.need(st, its, q, ctx, ret_slot, G.post, G.postR, C.nth(self.H.rets, st.nt), ms, G.postP, G.postPR,
                       last=False)
        for j, cc in G.retM:
            v = vs[j]
            lv, row, pv, off, facs = self.sref(st, lambda b: (b, 0) if b < m else None, cc, q)
            its.append(dict(kind=K.RETM, r1=self.erow(st, v, q), r2=row, r3=off, c=self.cell(C.mono(st.env, v)), J=v,
                            Y=pv, lv=lv))
            its.extend(facs)
        nv = list(G.nv)
        nv_slot = lambda b: (nv[b], 0) if b < len(nv) else None  # noqa: E731
        self.need(st, its, q, ctx, nv_slot, G.postN, G.postRN, ws, C.monos(st.env, nv))
        for a, b in G.retEq:
            its.extend(self.ret_eq(st, ret_slot, ms, a, b, q))
        for n in [n for n in st.rw if n >= st.n]:
            del st.rw[n]
        self.fas_pend = {}
        for f in self.fas_its + its:
            self.emit(q, **f)
        self.P.ret(st, vs)

    def ret_eq(self, st, sl, ms, a, b, q):
        """An own equation `(a, b)` at a return, `b` a constant (kind 22, `hv = 1`): a value with live rows of the
        cells `a` at the slots and `b`."""
        ca = C.instC(ms, a)
        if b[0] or ca is None:
            raise Unsup('retEq')
        rows = collections.defaultdict(list)            # value -> [(row, monomial)] live at `q`
        for v, r in st.re.items():
            if v not in self.opaque:
                rows[v].append((r, st.env[v]))
        for v, l in self.eq_rows.items():
            rows[v] += [(r, m) for r, m, lo, hi in l if lo <= q < hi]
        for v, l in sorted(rows.items()):
            ra = [r for r, m in l if m == ca]
            rb = [r for r, m in l if m == ((), b[1])]
            if ra and rb:
                self.cite(ra[0])
                self.cite(rb[0])
                lv, row, pv, off, facs = self.sref(st, sl, a, q)
                return [dict(kind=K.RETM, hv=1, r1=ra[0], r2=row, r3=off, c=self.cell(ca), J=v, Y=pv, lv=lv, X=b[1],
                             r4=rb[0])] + facs
        raise Unsup('retEq')

    def loop_ret(self, st, q, ctx):
        """A loop helper's `ret []` after its tail (`loopRetItem`): each guarantee at the parameters, at the exit
        slots (`hv = 1`, or `2` for a run), or a run `[counter, end)` accumulated (its point at the counter), the
        first that `heapc.py`'s `tailC` accepts."""
        X, G = self.X, self.H.sig
        ei = G.term[0][1]
        ip = self.tail_args[0]
        m = len(self.params)
        mp = C.monos(st.env, X.params)
        mx = C.setNth(mp, 1, C.mono(st.env, ip))
        ex = ei == ('val', 1)
        ws = Wits(C.nth(self.H.rets, st.nt))
        psl = lambda b: (b, 0) if b < m else None  # noqa: E731
        xsl = lambda b: (ip, 0) if b == 1 else ((b, 0) if b < m else None)  # noqa: E731

        def acc_cell(r):
            """The run `[counter, end)` over a base not over the counter, as its point at the counter."""
            if r[2] == ('val', 0) and r[3] == ei and C.noSlot0(r[0]):
                return (((0, r[1]),) + tuple(r[0][0]), r[0][1])
            return None
        its = []
        for cc in G.post:
            w = ws.next()
            for ms, sl, hv, ok in ((mp, psl, 0, True), (mx, xsl, 1, ex and C.noSlot0(cc))):
                c = C.instC(ms, cc) if ok else None
                if c is not None and C.ptOk(X, st, c, w):
                    self.pt_items(st, its, sl, cc, c, q, self.wit(st, c, w, q, ctx), hv)
                    break
            else:
                raise Unsup('tail-post')
        for r in G.postR:
            w = ws.next()
            for ms, sl, hv, ok in ((mp, psl, 0, True), (mx, xsl, 2, ex and C.noSlot0R(r))):
                Q = C.instR(ms, r) if ok else None
                if Q is not None and C.runOkD(X, st, Q, ws.ws, ws.i - 1) is not None:
                    wi = self.run_wits(st, Q, w, ws, q, ctx)
                    its.extend(self.srun(st, sl, r, Q, q, 0, hv=hv))
                    its.extend(wi)
                    break
            else:
                cc = acc_cell(r)
                c = C.instC(mp, cc) if cc else None
                if c is None or not C.ptOk(X, st, c, w):
                    raise Unsup('tail-runOk')
                self.pt_items(st, its, psl, cc, c, q, self.wit(st, c, w, q, ctx))
        for cc, offs in G.postP:
            for ms, sl, lv, ok in ((mp, psl, 0, True), (mx, xsl, 4, ex and C.noSlot0(cc))):
                c = C.instC(ms, cc) if ok else None
                if c is not None and C.ptrOk(X, st, c, offs, ws.ws, ws.i) is not None:
                    site = self.sref(st, sl, cc, q)
                    self.ptrw(st, its, c, offs, ws, q, ctx, (site[0] + lv,) + site[1:])
                    break
            else:
                raise Unsup('tail-pf')
        for r, offs in G.postPR:
            for ms, sl, hv, ok in ((mp, psl, 0, True), (mx, xsl, 2, ex and C.noSlot0R(r))):
                Q = C.instR(ms, r) if ok else None
                if Q is not None and C.ptrROk(X, st, Q, offs, ws.ws, ws.i) is not None:
                    self.need_pr(st, its, q, ctx, sl, r, Q, offs, ws, hv=hv)
                    break
            else:
                cc = acc_cell(r)
                c = C.instC(mp, cc) if cc else None
                if c is None or C.ptrOk(X, st, c, offs, ws.ws, ws.i) is None:
                    raise Unsup('tail-pr')
                self.ptrw(st, its, c, offs, ws, q, ctx, self.sref(st, psl, cc, q))
        if ws.peek() is not None:
            raise Unsup('tail-wits-left')
        for f in its:
            self.emit(q, **f)
        st.nt += 1

    # -- the walk
    def block(self, ss, st, p, e, b0):
        """The block `ss` from `p`, ending at `e`, starting at `b0`: the state after it."""
        top = self.depth == 0
        self.depth += 1
        ctx = (e, None, b0)
        for s in ss:
            k = s[0]
            if top:
                self.tops.append((p, len(self.ends)))
            self.flush(p)
            if k == 'a':
                self.atom(st, s[1], p, ctx)
                p += 1
            elif k == 'ite':
                c = s[1]
                ez = p + 1 + size(s[2])
                en = ez + size(s[3])
                s0 = C.zeroEq(st.copy(), c)
                if s0.eqs != st.eqs and s[2]:
                    self.zero_eqs(st, c, p + 1, ez)
                self.ends.append(ez)
                s1 = self.P.under(('zero', c), lambda: self.block(s[2], s0, p + 1, ez, p + 1))
                self.ends.append(en)
                s2 = self.P.under(('nonzero', c), lambda: self.block(s[3], st.cnt(s1), ez, en, ez))
                arms = [(C.endsRet(s[2]), st, s1, p + 1, ez, s[2]), (C.endsRet(s[3]), st.cnt(s1), s2, ez, en, s[3])]
                out = C.joinSt([a[:3] for a in arms], st, s2)
                self.join(st, out, arms, en, e, b0, p)
                st, p = out, en
            elif isinstance(s, DMatch):
                st, p = self.disp(st, s, p, ctx)
            elif k == 'match':
                q, cur, arms = p + 1, st, []
                for j, arm in enumerate(s[2]):
                    ea = q + size(arm)
                    self.ends.append(ea)
                    s1 = self.P.under(('arm', s[1], j), lambda: self.block(arm, cur.copy(), q, ea, q))
                    arms.append((C.endsRet(arm), cur, s1, q, ea, arm))
                    cur = st.cnt(s1)
                    q = ea
                out = C.joinSt([a[:3] for a in arms], st, arms[-1][2] if arms else st)
                self.join(st, out, arms, q, e, b0, p)
                st, p = out, q
            elif k == 'call':
                self.call(st, s, p, ctx)
                p += 1
            elif k == 'callIf':
                self.call_if(st, s, p, ctx)
                p += 1
            elif k == 'ret':
                self.ret(st, s, p, ctx)
                self.depth -= 1
                return st
            else:
                raise Unsup('stmt:' + k)
        self.depth -= 1
        return st

    def zero_eqs(self, st, c, q, ez):
        """Kind 9, `lv = 1`, at the zero arm `[q, ez)` of an `ite` on the sum `c = x + y`: rows of `x` and `y`, each of
        the other's cell, live in the arm."""
        ar = self.arow.get(c)
        if ar is None or not ar[3] <= q < ar[4]:
            return
        sc = scope(q, ez, q)
        for u, v in ((ar[1], ar[2]), (ar[2], ar[1])):
            if u in self.opaque or v in self.opaque:
                continue
            m = C.mono(st.env, v)
            rv = self.erow(st, v, q)
            r = self.row('E', (u, self.cell(m), sc))
            self.eq_rows[u].append((r, m, q, ez))
            self.emit(q, kind=K.COPY, lv=1, r1=r, r2=rv, r3=ar[0], c=pk(u, v), J=c, X=sc)

    def join(self, st, out, arms, fe, e, b0, t):
        """The join rows of the branch at `t` (arms `(ret, before, after, start, end, stmts)`, ending at `fe`), in
        the block `[b0, e)`: kind 16, then a source per falling-through arm (kind 17), at the next position."""
        new = [('W', n, out.sc[n]) for n in range(st.n, out.n) if n in out.sc and n not in st.sc]
        new += [('R', n, out.rs[n]) for n in range(st.nr, out.nr) if n in out.rs and n not in st.rs]
        if any(n not in st.pf for n in out.pf) or any(n not in st.pr for n in out.pr):
            raise Unsup('join-ptr')
        out.rw, out.rr = dict(st.rw), dict(st.rr)
        if not new:
            return
        if any(not a[5] for a in arms):
            raise Unsup('join-empty-arm')
        sc = scope(fe, e, b0)
        for tb, n, val in new:
            srcs = []
            for ret, s0, s1, a0, ea, _ in reversed(arms):
                if ret:
                    continue
                d, cnt = (s1.sc, 'n') if tb == 'W' else (s1.rs, 'nr')
                ref = None
                for x in range(getattr(s0, cnt), getattr(s1, cnt)):
                    if d.get(x) != val:
                        continue
                    rr = s1.rw.get(x) if tb == 'W' else (('R', s1.rr[x]) if x in s1.rr else None)
                    if rr is not None and (self.rows['W'][rr[1]][1] if rr[0] == 'W' else self.rows['R'][rr[1]][4]) \
                            // M20 == ea + a0 * M20:
                        ref = rr
                        break
                if ref is None or (tb == 'W' and ref[0] != 'W'):
                    raise Unsup('join-src')
                srcs.append((ref[1], a0, ea))
            if tb == 'W':
                r = self.row('W', (self.rows['W'][srcs[0][0]][0] if srcs else self.cell(val), sc, 0))
                out.rw[n] = ('W', r)
            else:
                r = self.row('R', (self.rows['R'][srcs[0][0]][:4] if srcs else None) + (sc,))
                out.rr[n] = r
            lv = 0 if tb == 'W' else 1
            self.pending.append([dict(kind=K.JOIN, r1=r, lv=lv, J=t, X=sc)] +
                                [dict(kind=K.SRC, r1=r, r2=s, lv=lv, c=ea + a0 * M20) for s, a0, ea in srcs])

    def flush(self, q):
        for its in self.pending:
            for f in its:
                self.emit(q, **f)
        self.pending = []

    def run(self, body):
        """The walk of `body` from the entry state."""
        G = self.H.sig
        m = len(self.params)
        if getattr(self.H, 'arms', None):
            raise Unsup('arms')
        if DISP_ON:
            if self.H.dups:
                raise Unsup('disp-dups')
            body = disp_low(body)
        if self.H.dups:
            body = C.dupB(self.H.dups, body)
        self.body = body
        self.n = size(body)
        if C.SEL is not None and any(over(e, C.SEL[0]) for e in G.pre + G.preP + G.prePR):
            # entry rows are over the parameters' bases (`preROk`), the walk's monomial of the selector its word
            raise Unsup('sel-entry')
        st = GSt()
        for i in range(m):
            st.env[i] = C.baseC(i)
        for i in range(m):
            st.re[i] = self.brow(i, 0)
        if C.SEL is not None and C.SEL[0] >= m:
            # a selector that is no parameter: its word's row from the root as well, where the path has its arm
            self.brow(C.SEL[0], 0)
        ms = C.monos(st.env, self.params) + [C.baseC(C.GB + j) for j in range(G.ghosts)]
        for p in C.instPP(ms, G.preP):
            st.rpf[st.n] = self.row('PF', (self.cell(p[0]), rng_got(p[1]), FULL))
            st.pushP(p)
        # at an arm, an entry run over the selector is a row over its base (`preROk`), which the arm's coverages and
        # members read (`rview`) by the path's facts on it (`root_facts`)
        ms0 = [C.mono0(i) for i in range(m)] + [C.mono0(C.GB + j) for j in range(G.ghosts)]
        for r, r0 in zip(C.instAllR(ms, G.preR), C.instAllR(ms0, G.preR)):
            st.rr[st.nr] = self.row('R', (self.cell(r0[0]), r0[1], self.cell(r0[2]), self.cell(r0[3]), FULL))
            if r0 != r:
                self.rview[st.rr[st.nr]] = r0
            st.pushR(r)
        for p in C.instPRL(ms, G.prePR):
            r = p[0]
            st.rq[st.nr] = self.row('Q', (self.cell(r[0]), r[1], self.cell(r[2]), self.cell(r[3]), rng_got(p[1]),
                                          FULL))
            st.pushPR(p)
        for _, offs in G.prePR:
            self.row('QR', rng_ab(offs) or (0, 0))
        for c in G.pre:
            self.row('P', self.cell(c))
        if G.term:
            if body[-2][0] != 'callIf' or body[-1] != ('ret', []) or G.term[0][0] != ('val', 0):
                raise Unsup('tail')
            self.tail_args = body[-2][3]
        self.guards = {s[1] for s in C.stmts(body) if s[0] in ('callIf', 'ite')}
        self.block(body, st, 0, self.n, 0)
        self.flush(self.n)

    # -- the certificate
    def tabs(self):
        """The tables' lanes and counts (`HLoc.Tabs`), in its fields' order."""
        # each list of bases placed once, longest first, and a prefix of a placed list read from its start: a product
        # that extends its first factor by one base then reads in place (`HLoc.appRow`)
        B, BE, at = [], [], {}
        for bs in sorted(self.bases, key=len, reverse=True):
            if bs not in at:
                at[bs] = len(BE)
                BE += [b * 2048 + e for b, e in bs]
                for k in range(1, len(bs)):
                    at.setdefault(bs[:k], at[bs])
        for bs, _ in sorted(self.bases.items(), key=lambda t: t[1]):
            B.append(at[bs] * 256 + len(bs))
        rows = self.rows
        flat = lambda t: [x for r in rows[t] for x in r]  # noqa: E731
        lanes = dict(W=flat('W'), P=rows['P'], R=flat('R'), F=flat('F'), M=flat('M'), E=flat('E'), B=B, BE=BE,
                     A=flat('A'), K=self.keys, PF=flat('PF'), Q=flat('Q'), QR=flat('QR'), EQ=flat('EQ'))
        counts = [len(rows['W']), len(rows['P']), len(rows['R']), len(rows['F']), len(rows['E']), len(rows['M']),
                  len(rows['A']), len(self.keys), len(rows['PF']), len(rows['Q']), len(rows['QR']), len(rows['EQ'])]
        return lanes, counts


def over(e, v):
    """A signature entry (a cell, an index, a run, with offsets) names the slot `v`."""
    if isinstance(e, tuple) and len(e) == 2 and e[0] == 'val':
        return e[1] == v
    if isinstance(e, tuple) and len(e) == 2 and isinstance(e[1], int) and isinstance(e[0], tuple) and \
            all(isinstance(b, tuple) and len(b) == 2 for b in e[0]):
        return any(b == v for b, _ in e[0])
    return isinstance(e, (tuple, list)) and any(over(y, v) for y in e)


def lt(lanes):
    """`HLoc.LT` of 64-bit lanes: chunks of `CHUNK` lanes, the leaves of a tree routed by the chunk index's low bits
    (a missing chunk a leaf `0`)."""
    ch = [packed.pack(lanes[i:i + CHUNK], LANE) for i in range(0, len(lanes), CHUNK)] or [0]
    n = 1
    while n < len(ch):
        n *= 2

    def go(ks):
        if len(ks) == 1:
            m = ch[ks[0]] if ks[0] < len(ch) else 0
            return f'.leaf ({packed.nat_hex(m)})' if m else '.leaf 0'
        return f'.node ({go(ks[0::2])}) ({go(ks[1::2])})'
    return go(list(range(n)))


def row_defs(x):
    """The tables and rows an item defines."""
    k = field(x, 'kind')
    if k in DEF_R4:
        r = field(x, 'r4')
        t = 'EQ' if k == K.PFD and field(x, 'hv') == 1 else DEF_R4[k]
        out = [(t, r)] if r != NONE else []
        if k == K.LOAD and field(x, 'J') == 1 and field(x, 'hv') == 2:
            out.append(('E', field(x, 'Vl')))
        return out
    if k == K.JOIN:
        return [(('W', 'R', 'E')[field(x, 'lv')], field(x, 'r1'))]
    if k == K.PERM and field(x, 'lv') == 7:
        return [(('W', 'R')[field(x, 'hv')], field(x, 'r1'))]
    if k in DEF_R1:
        return [(DEF_R1[k], field(x, 'r1'))]
    return []


# -- the walk's branch frames at each top-level statement (HeapLoc's `Fr`, `Fr.enter`, `branchFr`)
class Fr:
    __slots__ = ('t', 'x', 'ite', 'rest', 'nx', 'j', 'a', 'pa', 'pe', 'arms', 'emp')

    def __init__(self, **k):
        for a in self.__slots__:
            setattr(self, a, k[a])

    def copy(self, **k):
        return Fr(**dict({a: getattr(self, a) for a in self.__slots__}, **k))

    def enter(self, a, e):
        """`Fr.enter`: the next nonempty arm, from `a` to `e`, the empty arms before it passed."""
        nx, emp = self.nx, self.emp
        for i, arm in enumerate(self.rest):
            if arm:
                return self.copy(rest=self.rest[i + 1:], nx=nx + 1, j=nx, a=a,
                                 arms=[(a, e, not C.endsRet(arm))] + self.arms, emp=emp)
            nx, emp = nx + 1, True
        return None

    def lean(self):
        assert all(not r for r in self.rest)
        b = lambda x: 'true' if x else 'false'  # noqa: E731
        # an arm per line: Lean writes a reference's position in the `.ilean` by walking its line from the start,
        # so a frame on one line costs time quadratic in its length
        arms = ','.join(f'\n      ({a}, {e}, {b(f)})' for a, e, f in self.arms)
        return (f'⟨{self.t}, {"none" if self.x is None else f"some {self.x}"}, {b(self.ite)}, '
                f'[{", ".join("[]" for _ in self.rest)}], {self.nx}, {self.j}, {self.a}, {self.pa}, {self.pe}, '
                f'[{arms}], {b(self.emp)}⟩')


def frames_at_tops(body, n):
    """The frames before each top-level statement, as the walk leaves them."""
    out, fr = [], []

    def step(q, s, c):
        nonlocal fr
        e, t, a = c
        i = next((i for i, f in enumerate(fr) if f.t == t), len(fr))
        fs = fr[i:]
        if fs and fs[0].t == t and fs[0].a != a:
            f = fs[0].enter(a, e)
            assert f is not None
            fs = [f] + fs[1:]
        if s[0] in ('ite', 'match'):
            ite = s[0] == 'ite'
            fs = [Fr(t=q, x=s[1], ite=ite, rest=[s[2], s[3]] if ite else list(s[2]), nx=0, j=0, a=NONE, pa=c[2],
                     pe=c[0], arms=[], emp=False)] + fs
        fr = fs

    def block(ss, c, p, top=False):
        for s in ss:
            if top:
                out.append(list(fr))
            step(p, s, c)
            if s[0] == 'ite':
                ez = p + 1 + size(s[2])
                en = ez + size(s[3])
                block(s[2], (ez, p, p + 1), p + 1)
                block(s[3], (en, p, ez), ez)
                p = en
            elif s[0] == 'match':
                q = p + 1
                for arm in s[2]:
                    ea = q + size(arm)
                    block(arm, (ea, p, q), q)
                    q = ea
                p = q
            else:
                p += 1
    block(body, (n, NONE, 0), 0, True)
    return out


class Piece:
    """Top-level statements `[i, i')` from position `p`: their items, the ends they use, the state before them."""

    def __init__(self, i, p, e0, items):
        self.i, self.p, self.e0, self.items = i, p, e0, items


def chunks_of(path, k, n):
    """`k`'s body of `n` statements as `guest-core` writes it in the module `path`: its chunks `(name, first
    statement, statements)` (`core.c0 ++ core.c1 ++ …`, defined there or in a module of its pack it imports), or the
    whole body as one (`core.body`)."""
    def section(path):
        with open(path, encoding='utf-8') as f:
            text = f.read()
        a = text.find(f'namespace LeanVM.Guest.Fn.«{k}»\n')
        return text, (text[a:text.index(f'end LeanVM.Guest.Fn.«{k}»\n', a)] if a >= 0 else '')
    text, sec = section(path)
    body = re.search(r'noncomputable def body : List Core\.Stmt := data% Core\.flatR \[(c\d+(?:, c\d+)*)\]\n', sec)
    if body is None:
        return [('core.body', 0, n)]
    pack = os.path.basename(os.path.dirname(path))
    for m in re.findall(rf'^public import LeanVM\.Guest\.Pack\.«?{re.escape(pack)}»?\.(\w+)$', text, re.M):
        sec += section(os.path.join(os.path.dirname(path), m + '.lean'))[1]
    # in the body's order, whatever the order of the modules that define them
    cs = sorted(re.findall(r'statements (\d+) to (\d+) of the body\. -/\nnoncomputable def (c\d+) ', sec),
                key=lambda c: int(c[0]))
    assert [c for _, _, c in cs] == body.group(1).split(', '), k
    assert int(cs[-1][1]) + 1 == n, k
    return [(f'core.{c}', int(lo), int(hi) - int(lo) + 1) for lo, hi, c in cs]


def sel_starts(ss, x, r):
    """`(a, i)` for each statement `a` of the body `ss`: the walk's top-level statement `i` of the body at arm `r` of
    the selector `x` (`selL`) its arm starts at."""
    out, i = [], 0
    for a, s in enumerate(ss):
        out.append((a, i))
        i += len(I.sel_body([s], x, r))
    return out


def pieces(g, body, starts=None, forced=()):
    """Cuts at top-level statements, every `UNIT` positions and items, with the counters and frames at each cut. A
    piece starts at a statement `a` of the function's body, at the walk's top-level statement `i` (`starts`, by
    default the walk's own), and at each statement of `forced`."""
    tops, n = g.tops, g.n
    starts = starts or [(i, i) for i in range(len(tops))]
    pos = lambda i: tops[i][0] if i < len(tops) else n
    load = collections.Counter({q: len(v) for q, v in g.items.items()})
    cuts, acc = [starts[0]], 0
    for (_, i0), (a, i) in zip(starts, starts[1:]):
        acc += pos(i) - pos(i0) + sum(load[q] for q in range(pos(i0), pos(i)))
        if acc >= UNIT or a in forced:
            if i >= len(tops):
                raise Unsup('chunk-tail')
            cuts.append((a, i))
            acc = 0
    out = []
    for j, (a, i) in enumerate(cuts):
        p, e0 = tops[i]
        pe = pos(cuts[j + 1][1]) if j + 1 < len(cuts) else n + 1
        out.append(Piece(i, p, e0, [x for q in range(p, pe) for x in g.items.get(q, [])]))
        out[-1].a = a
    frames = frames_at_tops(body, n)
    cnt = dict(W=0, R=len(g.H.sig.preR), F=0, E=0, A=0, PF=len(g.H.sig.preP), Q=len(g.H.sig.prePR), EQ=0)
    for j, pc in enumerate(out):
        pc.cnt, pc.frames = dict(cnt), frames[pc.i]
        pc.e1 = out[j + 1].e0 if j + 1 < len(out) else len(g.ends)
        pc.i1 = out[j + 1].i if j + 1 < len(out) else None
        pc.a1 = out[j + 1].a if j + 1 < len(out) else None
        pc.p1 = out[j + 1].p if j + 1 < len(out) else None
        for x in pc.items:
            for d in row_defs(x):
                assert d[1] == cnt[d[0]], (j, d, cnt)
                cnt[d[0]] += 1
    lanes, counts = g.tabs()
    assert [cnt[t] for t in TABLES] == [counts[i] for i in (0, 2, 3, 4, 6, 8, 9, 11)], (cnt, counts)
    return out


# -- Lean

def nats(xs):
    return '[' + ', '.join(map(str, xs)) + ']'


def hexes(xs):
    return '[' + ', '.join(packed.nat_hex(x) for x in xs) + ']'


class Cert:
    """One `okBody`/`okLoop` certificate as Lean, in namespace `ns`: its data, its checks, its chain."""

    def __init__(self, k, ns, g, body, fn, cert, loop, chunks, sel=None, arm=False, disp=False):
        """`chunks`: the function's body's (`chunks_of`), from which each piece reads its statements when there are
        several and the certificate lists no continuation in a branch (`HCert.dups`); `sel = (xl, x, r, ss)`: the body
        at arm `r` of the selector `x` (in Lean `xl`) of the function's body `ss` (`selL`), each piece the arm of its
        own statements; `arm`: an arm of a dispatch's selector (`HLoc.okArm`, `fn` the function and `cert` the
        certificate shared)."""
        self.k, self.ns, self.g, self.fn, self.cert, self.loop, self.sel = k, ns, g, fn, cert, loop, sel
        # a split's arm: its `pre` read from the split's fused check (`HeapLoc.preAll`)
        self.fused = None
        # an arm after the first reads the first arm's theorems on the body's chunks (`Arm0.chunks`, …)
        self.sh = 'Arm0.' if sel and sel[2] > 0 else ''
        self.arm, self.disp = arm, disp
        # the callees' signatures the walks read, by function index (`sigOf`)
        self.sig = 'sigOf'
        self.body = f'({fn}).body' if loop else f'(CoreMode.bodyC ({cert}).dups ({fn}).body)'
        # a body written whole is cheap to slice; a split's arm is read at its arm (`selL`) piece by piece, a body
        # with dispatches at `dispL`
        self.chunks = chunks if sel or disp or (len(chunks) > 1 and (loop or not g.H.dups)) else None
        assert not (sel and g.H.dups)
        if self.chunks is None:
            self.ps = pieces(g, body)
        else:
            self.ps = pieces(g, body, sel and sel_starts(sel[3], sel[1], sel[2]), {c[1] for c in chunks})
            for pc in self.ps:
                pc.ci = max(i for i, c in enumerate(chunks) if c[1] <= pc.a)
        # piece `j`'s stream: its items, then the first item after it (none after the last with items)
        nxt = None
        for pc in reversed(self.ps):
            pc.next = nxt
            if pc.items:
                nxt = pc.items[0]
        self.last = max([j for j, pc in enumerate(self.ps) if pc.items] or [0])
        self.units = g.n + sum(len(pc.items) for pc in self.ps)
        # several pieces read the residuals and frame run cells from their tries stated once (`HLoc.gOfL`)
        self.lit = len(self.ps) >= LIT_PIECES and len(g.H.res) + len(g.H.fas) >= LIT_ENTRIES

    def cut(self, I, cnt, frames):
        fs = ','.join('\n    ' + f.lean() for f in frames)
        return (f'(HLoc.cut {I} [{fs}] '
                + ' '.join(str(cnt[t]) for t in TABLES) + ')')

    def data(self):
        """The tables, each piece's items and ends."""
        lanes, counts = self.g.tabs()
        out = [f'/-- `{self.k}`\'s tables. -/\nnoncomputable def tabs : HLoc.Tabs := data% ⟨' +
               ', '.join(lt(v) for v in lanes.values()) + ', ' + ', '.join(map(str, counts)) + '⟩']
        for j, pc in enumerate(self.ps):
            if j <= self.last:
                its = pc.items + ([pc.next] if j < self.last else [])
                out.append(f'noncomputable def items{j} : List ℕ := data% {hexes(its)}')
            out.append(f'noncomputable def ends{j} : List ℕ := data% {nats(self.g.ends[pc.e0:pc.e1])}')
        if self.lit:
            import emitc as E
            defs = []
            rt = ltrie('resT_', {i: f'(some ({E.lres(r)}))' for i, r in enumerate(self.g.H.res)}, 'CRes', defs)
            ft = ltrie('fasT_', {i: f'(some ({a}, {b}))' for i, (a, b) in enumerate(self.g.H.fas)}, '(ℕ × ℕ)', defs)
            out += [d.rstrip('\n') for d in defs]
            out.append(f'/-- The residuals\' trie. -/\n{ldef("resT", "Exec.Trie CRes", rt).rstrip()}')
            out.append(f'/-- The frame run cells\' trie. -/\n{ldef("fasT", "Exec.Trie (ℕ × ℕ)", ft).rstrip()}')
            out.append(f'theorem resT_eq : trieFrom ({self.cert}).res 0 .nil = resT :=\n  trieFrom_of_bfsTrie (by kernel_rfl)')
            out.append(f'theorem fasT_eq : trieFrom ({self.cert}).fas 0 .nil = fasT :=\n  trieFrom_of_bfsTrie (by kernel_rfl)')
        n = len(self.ps)
        out.append('/-- The arms\' ends. -/\nnoncomputable def ends : List ℕ := ' +
                   ' ++ ('.join(f'ends{j}' for j in range(n)) + ')' * (n - 1))
        out.append('/-- The stream. -/\nnoncomputable def items : List ℕ := HLoc.glue ' +
                   nats(f'items{j}' for j in range(self.last + 1)))
        return out

    def F(self, t):
        """The walk's statements of the statements `t`: at the arm (`selL`), or themselves."""
        if self.disp:
            return f'(HLoc.dispL ({t}))'
        return f'(Memory.selL {self.sel[0]} {self.sel[2]} ({t}))' if self.sel else f'({t})'

    def fw(self):
        """The wrapper `F` of the walk's statements (`F`), as a function."""
        if self.chunks is None:
            return 'id'
        if self.disp:
            return 'HLoc.dispL'
        return f'(Memory.selL {self.sel[0]} {self.sel[2]})' if self.sel else 'id'

    def slice(self, pc):
        """A piece's statements: from its chunk, the next ones up to the next piece's (the last, the rest), or from
        the body."""
        if self.chunks is None:
            sl = f'{self.body}.drop {pc.i}'
            return f'(({sl}).take {pc.i1 - pc.i})' if pc.i1 is not None else f'({sl})'
        L, a0, _ = self.chunks[pc.ci]
        sl = f'{L}.drop {pc.a - a0}'
        return self.F(f'({sl}).take {pc.a1 - pc.a}' if pc.a1 is not None else f'{sl} ++ []')

    def checks(self):
        """The kernel's checks of each piece: `(units, declarations)`."""
        g, wk = self.g, f'(HLoc.gOf tabs pows {self.sig} {self.fn} {self.cert})'
        if self.arm:
            x, r = self.sel[1], self.sel[2]
            wk = f'(HLoc.gArm tabs pows {self.sig} (selF {x} {r} {self.fn}) {self.cert} {x} {r})'
        out = []
        lp, lw = ('HLoc.pieceOk_of_K', 'HLoc.walkOk_of_K') if not self.lit else (
            ('HLoc.pieceOk_of_LA resT_eq fasT_eq', 'HLoc.walkOk_of_LA resT_eq fasT_eq') if self.arm else
            ('HLoc.pieceOk_of_L resT_eq fasT_eq', 'HLoc.walkOk_of_L resT_eq fasT_eq'))
        for j, pc in enumerate(self.ps):
            ds = []
            if j <= self.last:
                ds.append(f'theorem items_ok{j} : HLoc.items tabs items{j} = true := HLoc.items_of_K (by rw [← HLoc.itemsK.kc_eq]; decide +kernel)')
            if pc.i1 is not None:
                I0 = f'items{j}' if j <= self.last else '[]'
                I1 = '[]' if j >= self.last else f'[{pc.next}]'
                c1 = self.ps[j + 1]
                ds.append(f'theorem piece{j} : HLoc.pieceOk {wk} {g.n} {self.slice(pc)} {pc.p} '
                          f'{self.cut(I0, pc.cnt, pc.frames)} ends{j} {pc.p1} '
                          f'{self.cut(I1, c1.cnt, c1.frames)} = true :=\n'
                          f'  HLoc.pieceOk_take {self.fw()} ({lp} (by rw [← HLoc.pieceOkK.kc_eq]; decide +kernel))')
                if j < self.last:
                    ds.append(f'theorem next{j} : (HLoc.glue {nats(f"items{i}" for i in range(j + 1, self.last + 1))})'
                              f'.head? = some {pc.next} := by decide +kernel')
            else:
                I0 = f'items{j}' if j <= self.last else '[]'
                ds.append(f'theorem piece{j} : HLoc.walkOk {wk} {self.slice(pc)} {g.n} {pc.p} '
                          f'{self.cut(I0, pc.cnt, pc.frames)} ends{j} = true :=\n'
                          f'  HLoc.walkOk_{"drop" if self.chunks is None else "app"} {self.fw()} ({lw} (by rw [← HLoc.walkOkK.kc_eq]; decide +kernel))')
            out.append(((pc.p1 if pc.p1 is not None else g.n) - pc.p + len(pc.items), ds))
        return out

    def pre(self):
        """What the chain reads of the data alone: `pre`, the signature lists' lengths and the body's chunks."""
        g, sig = self.g, self.g.H.sig
        fn = f'(selF {self.sel[1]} {self.sel[2]} {self.fn})' if self.arm else self.fn
        # the body (its chunks joined by `Core.flatR`) by the recursors (`HLoc.preBodyF`, `HLoc.preLoopF`)
        b0, P0 = 'core.body', 'rfl'
        if self.loop and fn == 'core':
            # the loop's end from the loop table (`Res.endOfFn_at`), not from its tail on the body
            out = [f'theorem pre : HLoc.preLoop tabs {fn} {self.cert} {g.n} = true :=\n'
                   f'  HLoc.preLoop_of_E (Res.endOfFn_at (j := idx% «{self.k}») (by rw [coreProgram_length]; decide)'
                   f' (by kernel_rfl)) (by rw [← HLoc.preLoopE.kc_eq]; decide +kernel)']
        elif self.loop:
            B, P = (f'(HLoc.dispL {b0})', f'(congrArg HLoc.dispL {P0})') if self.disp else (b0, P0)
            out = [f'theorem pre : HLoc.preLoop tabs {fn} {self.cert} {g.n} = true := by\n'
                   f'  rw [← HLoc.preLoopF_eq (f := {fn}) (B := {B}) {P}]; decide +kernel']
        else:
            if self.arm or (self.sel and not self.disp):
                x = self.sel[1] if self.arm else self.sel[0]
                B, P = f'(HLoc.selD {x} {self.sel[2]} {b0})', f'(HLoc.selD_body {P0})'
            elif self.disp:
                B, P = f'(HLoc.dispL {b0})', f'(congrArg HLoc.dispL {P0})'
            else:
                B, P = b0, P0
            proof = 'rw [← HLoc.preBodyF.kc_eq]; decide +kernel' if self.fused is None else f'exact {self.fused}'
            out = [
                f'theorem pre : HLoc.preBody tabs {fn} {self.cert} {g.n} = true := by\n'
                f'  rw [← HLoc.preBodyF_eq (f := {fn}) (B := {B}) {P}]; {proof}']
        for f in ('preR', 'preP', 'prePR'):
            out.append(f'theorem n_{f} : ({self.cert}).sig.{f}.length = {len(getattr(sig, f))} := by decide +kernel')
        if self.chunks is not None:
            if not self.loop:
                out.append(f'theorem dups : ({self.cert}).dups = [] := by decide +kernel')
            if self.sh:
                return out
            cs = self.chunks
            rhs = f'{cs[0][0]}.drop 0 ++ ' + ''.join(f'({c} ++ ' for c, _, _ in cs[1:]) + '[]' + ')' * (len(cs) - 1)
            out.append(f'/-- The body\'s chunks. -/\ntheorem chunks : Core.Fn.body core = {rhs} := by\n'
                       f'  show core.body = _\n'
                       f'  simp only [{"core.body, Core.flatR_eq, List.flatten_cons, List.flatten_nil, " if len(cs) > 1 else ""}'
                       'List.append_nil, List.drop_zero]')
            out += [f'theorem end{i} : ({c}.drop {m}).isEmpty = true := by decide +kernel'
                    for i, (c, _, m) in enumerate(cs[:-1])]
        return out

    def chain(self):
        """The pieces chained into `okBody` or `okLoop` (`ok`), from `pre`."""
        g = self.g
        nm = 'okLoop' if self.loop else 'okArm' if self.arm else 'okBody'
        out = []
        steps = []
        F = f'(F := Memory.selL {self.sel[0]} {self.sel[2]})' if self.sel else '(F := fun l ↦ l)'
        hF = f'(HLoc.selL_append {self.sel[0]} {self.sel[2]})' if self.sel else '(fun _ _ ↦ rfl)'
        if self.disp:
            F, hF = '(F := HLoc.dispL)', 'HLoc.dispL_append'
        for j, pc in enumerate(self.ps):
            if pc.i1 is None:
                break
            nil = '' if j < self.last else '_nil'
            nx = f' next{j}' if j < self.last else ''
            if j == self.last:
                steps.append('rw [HLoc.glue_one]')
            if self.chunks is None:
                steps.append(f'refine (HLoc.walkOk_piece{nil} (a\' := {pc.i1}) piece{j}{nx} rfl).trans ?_')
                continue
            L, a0, m = self.chunks[pc.ci]
            steps.append(f'refine (HLoc.walkOk_chunk{nil} {F} {hF} (a\' := {pc.a1 - a0}) piece{j}{nx} rfl).trans ?_')
            if pc.a1 == a0 + m:
                steps.append(f'refine (HLoc.walkOk_chunkNext {F} {self.sh}end{pc.ci}).trans ?_')
        steps += (['rw [HLoc.glue_one]'] if self.last == len(self.ps) - 1 else []) + [f'exact piece{len(self.ps) - 1}']
        head = f'tabs pows {self.sig} {self.fn} {self.cert} {g.n} ends items'
        if self.arm:
            head = f'tabs pows {self.sig} {self.fn} {self.cert} {self.sel[1]} {self.sel[2]} {g.n} ends items'
        start = ['HLoc.walkOk_drop0']
        if self.chunks is not None:
            start = [f'{self.sh}chunks']
            if self.loop and self.disp:
                start = ['HLoc.dispF_body'] + start
            if not self.loop:
                start = ['dups', 'HLoc.bodyC_selF' if self.sel else 'HLoc.bodyC_dispF' if self.disp else
                         'HLoc.bodyC_nil'] + start
        rws = ', '.join([f'HLoc.{nm}W', 'pre', 'n_preR', 'n_preP', 'n_prePR', 'Bool.true_and', *start, 'items',
                         'ends'])
        out.append(f'theorem walk : HLoc.{nm}W {head} = true := by\n  rw [{rws}]\n' +
                   ''.join(f'  {s}\n' for s in steps).rstrip('\n'))
        glued = 'rfl'
        for j in range(self.last, -1, -1):
            glued = f'HLoc.items_glue_cons items_ok{j} ({glued})'
        out.append(f'/-- `{self.k}`\'s heap check by its lean items. -/\n'
                   f'theorem ok : HLoc.{nm} {head} = true := by\n'
                   f'  rw [HLoc.{nm}, walk, Bool.and_true]; exact {glued}')
        return out


def namespace(ns, decls, header=''):
    return (f'namespace {ns}\n\n@[expose] public noncomputable section\n\n{header}' + '\n\n'.join(decls) +
            f'\n\nend\n\nend {ns}\n')


class Function:
    """A function's certificates (one, or one per arm of a split) and its final theorem, `Fn.«k».heap_okL`."""

    def __init__(self, k, certs, split, po, imports, sel=None, disp=False):
        """`split`: one certificate per arm, of a split (`HLoc.okSplit`) or, `sel = (x, n)`, of a dispatch's selector
        (`HLoc.okSel`); `names`: the callees' names, as `csigs` lists them."""
        self.k, self.certs, self.split, self.po, self.imports, self.sel = k, certs, split, po, imports, sel
        self.disp = disp
        self.units = sum(c.units for c in certs)
        self.ns = f'LeanVM.Guest.Fn.«{k}»'

    def data(self):
        sig = (f'/-- `{self.k}`\'s signatures: its own, its callees\'. -/\nabbrev sigOf : FnId → HSig :=\n'
               '  CoreMode.sigOfL core.id hcert.sig csigs')
        out = [namespace(f'{self.ns}.HeapLoc', [sig] + ([] if self.split else self.certs[0].data()))]
        if self.split:
            out += [namespace(c.ns, c.data()) for c in self.certs]
        return out

    def checks(self):
        """Per certificate, its pieces' checks: `(namespace, units, declarations)`."""
        return [(c.ns, u, ds) for c in self.certs for u, ds in c.checks()]

    def pre(self):
        """What the chain reads of the data alone: each certificate's, and the split's or selector's check. A split's
        shared check and its arms' `pre` are one declaration (`HeapLoc.preAll`, `HLoc.splitPreF`), which evaluates the
        body and each arm's once."""
        if self.split and not self.sel and all(not c.loop for c in self.certs):
            for r, c in enumerate(self.certs):
                c.fused = f'HLoc.preBodyF_of_pre {r} HeapLoc.preAll rfl rfl'
        out = [namespace(c.ns, c.pre()) for c in self.certs]
        if self.sel:
            x, n = self.sel
            out.append(namespace(self.ns, [f'theorem HeapLoc.sel : HLoc.selOk core {x} {n} = true := by decide +kernel']))
        elif self.split:
            b0, P0 = 'core.body', 'rfl'
            sp = f'HLoc.splitOkF core hcert {b0}'
            if self.certs[0].fused is None:
                decls = ['theorem HeapLoc.split : splitOk core hcert = true := by\n'
                         f'  rw [← HLoc.splitOkF_eq (f := core) (B := {b0}) {P0}]; decide +kernel']
                out.append(namespace(self.ns, decls))
            else:
                arms = ',\n    '.join(f'({c.ns}.tabs, {c.g.n})' for c in self.certs)
                pre_all = f'theorem HeapLoc.preAll : HLoc.splitPreF core hcert {b0} [\n    {arms}] = true := by\n  rw [← HLoc.splitPreF.kc_eq]; decide +kernel'
                decls = ['theorem HeapLoc.split : splitOk core hcert = true := by\n'
                         f'  rw [← HLoc.splitOkF_eq (f := core) (B := {b0}) {P0}]; exact HLoc.splitOkF_of_pre HeapLoc.preAll']
                # the fused check first: the arms' `pre` read it
                out.insert(0, namespace(self.ns, [pre_all]))
                out.append(namespace(self.ns, decls))
        return out

    def chain(self):
        out = [namespace(c.ns, c.chain()) for c in self.certs]
        if self.sel:
            x, n = self.sel
            arms = ', '.join(f'(HeapLoc.Arm{r}.tabs, {c.g.n}, HeapLoc.Arm{r}.ends, HeapLoc.Arm{r}.items)'
                             for r, c in enumerate(self.certs))
            chain = f'HLoc.okArms_nil pows HeapLoc.{self.certs[0].sig} core hcert {x} {n}'
            for r in range(n - 1, -1, -1):
                chain = f'HLoc.okArms_cons HeapLoc.Arm{r}.ok ({chain})'
            final = [f'/-- `{self.k}`\'s heap check, arm by arm at its dispatch\'s selector. -/\n'
                     f'theorem heap_okL : HLoc.okSel pows HeapLoc.sigOf core hcert {x} [{arms}] = true :=\n'
                     f'  HLoc.okSel_of HeapLoc.sel ({chain})']
        elif self.split:
            arms = ', '.join(f'(HeapLoc.Arm{r}.tabs, {c.g.n}, HeapLoc.Arm{r}.ends, HeapLoc.Arm{r}.items)'
                             for r, c in enumerate(self.certs))
            chain = f'HLoc.armsGo_nil pows HeapLoc.{self.certs[0].sig} core hcert {len(self.certs)}'
            for r in range(len(self.certs) - 1, -1, -1):
                chain = f'HLoc.armsGo_cons HeapLoc.Arm{r}.ok ({chain})'
            final = [f'/-- `{self.k}`\'s heap check, arm by arm. -/\n'
                     f'theorem heap_okL : HLoc.okSplit pows HeapLoc.sigOf core hcert [{arms}] = true := by\n'
                     f'  rw [HLoc.okSplit, HeapLoc.split, Bool.true_and]\n'
                     f'  exact {chain}']
        else:
            c = self.certs[0]
            nm = ('okLoopD' if self.disp else 'okLoop') if c.loop else 'okDisp' if self.disp else 'okBody'
            final = [f'/-- `{self.k}`\'s heap check. -/\ntheorem heap_okL : HLoc.{nm} HeapLoc.tabs pows HeapLoc.sigOf '
                     f'core hcert {c.g.n} HeapLoc.ends HeapLoc.items = true :=\n  HeapLoc.ok']
        return out + [namespace(self.ns, final)]


def module(mod, what, imports, parts):
    """A module of `parts`, elaborated one declaration after another (`Elab.async` off): as parallel tasks they contend
    for the environment's shared reference counts, about twice the CPU for the same instructions. The tries' equations
    (`resT_eq`) read `ListTrie` in their proofs alone, so it is imported privately."""
    tries = any('trieFrom_of_bfsTrie' in p for p in parts)
    return (HEADER(mod, what) + ''.join(f'public import {m}\n' for m in sorted(imports)) +
            'public meta import LeanVM.Guest.DataLit\npublic meta import LeanVM.Guest.Packed.NatLit\n'
            + ('import LeanVM.Guest.CoreMode.ListTrie\n' if tries else '') +
            'meta import LeanVM.KernelRfl\n\n'
            'set_option maxRecDepth 100000\nset_option Elab.async false\n\nopen LeanVM.Guest.CoreMode\n\n' + '\n'.join(parts))


def lean_mod(*parts, root='GenHL'):
    return f'LeanVM.Guest.CoreMode.{root}.' + '.'.join(f'«{p}»' for p in parts[:-1]) + '.' + parts[-1]


def files_of(fns):
    """The modules of the functions `fns` (`Function`s), by group of packs (`genfiles.pack_group`)."""
    files = {}
    by_pack = collections.defaultdict(list)
    for f in fns:
        by_pack[f.po[0]].append(f)
    by_group = collections.defaultdict(list)
    for pack, fs in sorted(by_pack.items()):
        by_group[genfiles.pack_group(pack)] += [f for f in fs if f.units <= BUDGET]
        for f in fs:
            if f.units > BUDGET:
                big(files, pack, f)
    for pack, small in sorted(by_group.items()):
        groups, cur, acc = [], [], 0
        for f in small:
            if cur and acc + f.units > GROUP_BUDGET:
                groups.append(cur)
                cur, acc = [], 0
            cur.append(f)
            acc += f.units
        if cur:
            groups.append(cur)
        for i, grp in enumerate(groups):
            imps = set().union(*(f.imports for f in grp))
            parts = [t for f in grp for t in f.data()]
            parts += [namespace(ns, ds) for f in grp for ns, _, ds in f.checks()]
            parts += [t for f in grp for t in f.pre() + f.chain()]
            files[os.path.join(OUT, pack, f'Heap{i}.lean')] = module(
                lean_mod(pack, f'Heap{i}'),
                f'The heap checks by lean items of `{grp[0].k}`' + (f' and {len(grp) - 1} more.' if len(grp) > 1
                                                                     else '.'), imps, parts)
    return files


def big(files, pack, f):
    """A function over `BUDGET`: its data, its checks in modules of about `PIECES` units, its chain."""
    d = os.path.join(OUT, pack, f.k)
    data = lean_mod(pack, f.k, 'Data')
    files[os.path.join(d, 'Data.lean')] = module(data, f'`{f.k}`\'s lean items and tables.', f.imports,
                                                       f.data())
    groups, cur, acc = [], [], 0
    for ns, u, ds in f.checks():
        if cur and acc + u > PIECES:
            groups.append((acc, cur))
            cur, acc = [], 0
        cur.append((ns, ds))
        acc += u
    groups.append((acc, cur))
    # the smallest part goes with the chain, which waits for the others
    last = min(range(len(groups)), key=lambda i: groups[i][0])
    mods = []
    for i, (_, grp) in enumerate(g for j, g in enumerate(groups) if j != last):
        mods.append(lean_mod(pack, f.k, f'Pieces{i}'))
        files[os.path.join(d, f'Pieces{i}.lean')] = module(mods[-1], f'`{f.k}`\'s pieces checked, part {i}.',
                                                           {data}, [namespace(ns, ds) for ns, ds in grp])
    files[os.path.join(d, 'Ok.lean')] = module(lean_mod(pack, f.k, 'Ok'), f'`{f.k}`\'s heap check by lean items.',
                                               set(mods) | {data},
                                               [namespace(ns, ds) for ns, ds in groups[last][1]] + f.pre() + f.chain())


# -- the functions

def sel_of(k, H):
    """A body checked arm by arm at its dispatch's selector (`HLoc.okSel`): `(x, n)` of its first top-level dispatch, on
    `V.n x`, of `n` arms, the certificate not split; else `None`."""
    d = next((s for s in I.CORE[k][1] if s[0] == 'dispatch'), None)
    return (d[1], len(d[2])) if d and not getattr(H, 'arms', None) else None


def strip(q, c):
    """The residual `q`, the condition `c` dropped from its `under`s."""
    if q[0] != 'under':
        return q
    g = tuple(d for d in q[1] if d != c)
    return ('under', g, strip(q[2], c)) if g else strip(q[2], c)


def sel_certs(k, sel, H0, rk):
    """Each arm `r`'s certificate of `k` at its selector `sel = (x, n)` (`HLoc.okArm`), solved at the root `arm x r`
    (`callc.infer_one`) under the route's feature sets and hooks (`callcres.solve`), on the shared certificate `H0`:
    its residuals (an arm's is `H0`'s, up to the root's condition), signature, reads' keys and offsets, ghost words (an
    arm's among `H0`'s), frame run cells, words at cells and continuations."""
    import callc
    import callcres
    import route
    if rk.get('hcs'):
        raise Unsup('sel-hcs')
    S = route.sigs()
    EM = callc._em()

    def arms():
        out = []
        for r, A in enumerate(callc.infer_one(k, S, sel=sel)['certs']):
            c = ('arm', sel[0], r)
            norm = [strip(q, c) for q in H0.res]

            def idx(j, A=A, c=c, norm=norm):
                q = A.res[j]
                if q in H0.res:
                    return H0.res.index(q)
                if strip(q, c) not in norm:
                    raise callc.No('sel-res')
                return norm.index(strip(q, c))
            if set(A.reads) != set(H0.reads) or vars(A.sig) != vars(H0.sig) or \
                    any(g not in H0.gargs for g in A.gargs) or [A.fas, A.ders, A.dups] != [H0.fas, H0.ders, H0.dups]:
                raise callc.No('sel-shared')
            B = C.HCert(H0.sig)
            B.res, B.gargs, B.fas, B.ders, B.dups = H0.res, H0.gargs, H0.fas, H0.ders, H0.dups
            B.reads = {key: EM.wit_res(w, idx) for key, w in A.reads.items()}
            B.calls = [[EM.wit_res(w, idx) for w in ws] for ws in A.calls]
            B.rets = [[EM.wit_res(w, idx) for w in ws] for ws in A.rets]
            B.divs, B.hvs, B.eqs = A.divs, A.hvs, A.eqs
            out.append(B)
        return out
    with callcres.hooked() as saved:
        out, err = callcres.solve(k, saved, arms)
    if out is None:
        raise Unsup('sel: ' + str(err).split(':')[0])
    return out


_RESULTS = []


def results():
    """The bodies with calls' and the loop helpers' results, `(R, loop)`, loaded once (before the workers fork)."""
    if not _RESULTS:
        import callc
        import loopcc
        _RESULTS.extend(((callc.results()[0], False), (loopcc.results()[0], True)))
    return _RESULTS


def functions(only=None):
    """`(k, arms, H, sigOf, params, body, loop, sel)` of each certificate the check reads: a body with calls, each arm
    of a split or (`sel`, `HLoc.okSel`) of a dispatch's selector, a loop helper (`arms` the arm's index, else `None`;
    `H` the reason the encoding does not cover the function, if one)."""
    import callc
    for R, loop in results():
        for k in sorted(R):
            if only and k not in only or in_heapc(k):
                continue
            H = R[k]['cert']
            sigs = {I.callee(f): h for f, h in R[k]['cs'].items()}
            sigOf = (lambda g, sigs=sigs, k=k, G=H.sig: G if I.callee(g) == k else sigs.get(I.callee(g), C.EMPTY))
            sel = None if loop or k in DISPL else sel_of(k, H)
            if getattr(H, 'arms', None):
                for r in range(len(H.arms)):
                    with I.at_arm(k, (H.sel, r)):
                        yield k, r, callc.arm_cert(H, r), sigOf, I.CORE[k][0], I.arm_body(k), loop, None
            elif sel:
                try:
                    As = sel_certs(k, sel, H, R[k])
                except Unsup as e:
                    yield k, None, e, sigOf, None, None, loop, sel
                    continue
                for r, A in enumerate(As):
                    with I.at_arm(k, (sel[0], r)):
                        yield k, r, A, sigOf, I.CORE[k][0], I.arm_body(k), loop, sel
            else:
                yield k, None, H, sigOf, I.CORE[k][0], I.CORE[k][1], loop, None


# a certificate's tries are literals (`Cert.lit`) from this many pieces and entries
LIT_PIECES, LIT_ENTRIES = 3, 16


def ltrie(prefix, d, typ, defs):
    """The trie `trieFrom` builds of the entries `d` (key to the text of an `Option typ`), as `.node`s, a subtree
    longer than `heapwin.CXSHARE` a `def` (into `defs`), named from `prefix`."""
    import heapwin as W
    t = None
    for k in sorted(d):
        if k < W.KEYMAX:
            t = W.tset(t, d[k], W.DEPTH, k)
    cnt = [0]

    def go(t):
        if t is None:
            return '.nil'
        out = f'(.node {"none" if t[0] is None else t[0]} {go(t[1])} {go(t[2])})'
        if len(out) > W.CXSHARE:
            name = f'{prefix}{cnt[0]}'
            cnt[0] += 1
            defs.append(ldef(name, f'Exec.Trie {typ}', out))
            return name
        return out
    return go(t)


def ldef(name, typ, text):
    import heapwin as W
    return W.ldef(name, typ, text)


# the walks that kept their unused rows because the walk without them failed (`walk`)
FALLBACKS = []


def walk(H, sigOf, params, body):
    """The walk, then again without the values' rows no item cites (`Gen.kept`), if that walk goes through; else the
    first walk, noted in `FALLBACKS`."""
    g = Gen(H, sigOf, params, body)
    g.run(body)
    keep = g.kept()
    if len(keep) == g.ndef:
        return g
    g2 = Gen(H, sigOf, params, body, keep)
    try:
        g2.run(body)
    except (Unsup, C.Fail) as e:
        FALLBACKS.append(type(e).__name__)
        return g
    return g2


class Text:
    """A `Function`'s text, written in a worker process (`collect`): what `files_of` and `big` read of it."""

    def __init__(self, f):
        self.k, self.units, self.po, self.imports = f.k, f.units, f.po, f.imports
        # in the order they are read (`pre` sets what `chain` reads)
        self._data, self._checks, self._pre, self._chain = f.data(), f.checks(), f.pre(), f.chain()

    def data(self):
        return self._data

    def checks(self):
        return self._checks

    def pre(self):
        return self._pre

    def chain(self):
        return self._chain


def collect(only=None):
    """The functions every certificate of which the encoding covers, as `Text`s; the others' reasons. Each function on
    its own, in worker processes (`pmap.py`), the longest bodies first."""
    from pmap import pmap
    ks = {k for R, _ in results() for k in R if (not only or k in only) and not in_heapc(k)}
    ks = sorted(ks, key=lambda k: -len(I.CORE[k][1]))
    fns, why = [], {}
    import heap
    po = heap.pack_of()

    def one(k):
        FALLBACKS.clear()
        fs, w = _collect({k}, po)
        return [Text(f) for f in fs], w, list(FALLBACKS)
    for fs, w, fb in pmap(one, ks):
        fns += fs
        why.update(w)
        FALLBACKS.extend(fb)
    return sorted(fns, key=lambda f: f.k), why


def _collect(only, po):
    """`collect`'s functions as `Function`s, in this process; `po`: `heap.pack_of()`."""
    import callc
    gens = collections.defaultdict(list)
    why = {}
    sels = {}
    for k, r, H, sigOf, params, body, loop, sel in functions(only):
        if k in why:
            continue
        sels[k] = sel
        try:
            if isinstance(H, Exception):
                raise H
            global DISP_ON
            DISP_ON = k in DISPL
            try:
                with C.at_sel(sel[0], r) if sel else contextlib.nullcontext():
                    g = walk(H, sigOf, params, body)
            finally:
                DISP_ON = False
            gens[k].append((r, g, g.body, loop))
        except Unsup as e:
            why[k] = str(e.args[0])
        except C.Fail:
            why[k] = 'fail'
    out = []
    for k, gs in sorted(gens.items()):
        if k in why:
            continue
        pack, mod = po[k]
        loop = gs[0][3]
        imports = {'LeanVM.Guest.CoreMode.HeapLocFast', genfiles.pack_module('CoreMode.Pows', pack),
                   f'LeanVM.Guest.Pack.«{pack}».{mod}', genfiles.pack_module('CoreMode.GenDataLC' if loop else 'CoreMode.GenDataC', pack)}
        if loop and os.path.exists(genfiles.pack_path(os.path.join(os.path.dirname(GEN), 'GenDataC'), pack)):
            imports.add(genfiles.pack_module('CoreMode.GenDataC', pack))
        if loop:
            imports.add('LeanVM.Guest.CoreMode.Fam.LoopIdx')
        split = gs[0][0] is not None
        chunks = chunks_of(os.path.join(LEAN_VM, 'LeanVM', 'Guest', 'Pack', pack, mod + '.lean'), k, len(I.CORE[k][1]))
        certs = []
        sel = sels[k]
        for r, g, body, _ in gs:
            ns = f'LeanVM.Guest.Fn.«{k}».HeapLoc' + (f'.Arm{r}' if split else '')
            if sel:
                certs.append(Cert(k, ns, g, body, 'core', 'hcert', loop, chunks, (str(sel[0]), sel[0], r, I.CORE[k][1]),
                                  arm=True))
                continue
            fn, cert = ('core', 'hcert') if not split else \
                (f'(selF hcert.sel {r} core)', f'(hcert.arm hcert.arms[{r}]!)')
            if k in DISPL:
                certs.append(Cert(k, ns, g, body, '(HLoc.dispF core)', cert, loop, chunks, disp=True))
                continue
            certs.append(Cert(k, ns, g, body, fn, cert, loop, chunks,
                              ('hcert.sel', callc.split_of(k)[0], r, I.CORE[k][1]) if split else None))
        out.append(Function(k, certs, split, (pack, mod), imports, sel, disp=k in DISPL))
    return out, why


def scan():
    fns, why = collect()
    print(sorted(collections.Counter(why.values()).items(), key=lambda t: -t[1]))
    print(len(fns), 'functions,', sum(f.units for f in fns), 'units; largest:',
          sorted((f.units, f.k) for f in fns)[-10:])


def main():
    check = '--check' in sys.argv
    if '--scan' in sys.argv:
        return scan()
    only = set(sys.argv[sys.argv.index('--fn') + 1].split(',')) if '--fn' in sys.argv else None
    if '--pack' in sys.argv:
        import heap
        packs = set(sys.argv[sys.argv.index('--pack') + 1].split(','))
        only = (only or set()) | {k for k, (pack, _) in heap.pack_of().items() if pack in packs}
    if only is not None:
        # their groups' functions, which share their modules
        import heap
        po = heap.pack_of()
        gs = {genfiles.pack_group(po[k][0]) for k in only if k in po}
        only = {k for k, (pack, _) in po.items() if genfiles.pack_group(pack) in gs}
    fns, why = collect(only)
    if FALLBACKS:
        print(f'heaploc: {len(FALLBACKS)} walks kept their unused rows ({", ".join(sorted(set(FALLBACKS)))})',
              file=sys.stderr)
    files = files_of(fns)
    existing = [] if only else [os.path.join(dp, f) for dp, _, fs in os.walk(OUT) for f in fs]
    stale = genfiles.sync(files, existing, check)
    print(f'heaploc: {len(fns)} functions, {len(files)} modules, {len(stale)} stale', file=sys.stderr)
    if why:
        sys.exit('heaploc: not covered, outside HEAPC: ' + ', '.join(f'{k} ({w})' for k, w in sorted(why.items())))
    genfiles.fail_if_stale(stale, check, LEAN_VM, 10)


if __name__ == '__main__':
    main()
