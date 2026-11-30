#!/usr/bin/env python3
"""Mutation tests of the completeness family's checker (`Guest/BytecodeLevel/CompletenessCerts/`): every mutant of a function's
certificate the checks accept is either declared soundness-neutral (`rule`, `TRIAGED`) or a gap in the checker.

For each function, from its generated certificate (`Guest/Pack/*/Cplc.lean`, its layout, value table and arms' ends,
and the skeleton's context in `CplcSk.lean`, `BytecodeLevel.CompletenessCerts.sxOf`), a mutant changes one thing: a field of a record (an atom, a segment,
a control statement, a block, a run, an offset's lane, a value's lane, an entry of the certificate's own tables) to
its value `± 1`, `0`, its width's most or a sentinel of its kind (the code's length, the body's positions, the
blocks' number, the frame size, each `+ 1`); a record dropped, duplicated (shifting the rest, or over the next),
swapped with the next, replaced by a later one of its kind, appended past the end, or garbage past the end; a lane
chunk dropped or garbage appended; a count or an arm's end. Each is a Lean `example` that the family's checks
(`Local.Layout.ok`, `pcOk`, `segOk`, `skelOk`, `rowsOk`, `tabsOk`, `vcOk`, and the instruction count and next frame
the skeleton's literals pin) reject it, by `decide +kernel`, beside one that they accept the certificate itself. The
files go to `.lake/cplc-mut/`, are checked by `lake env lean` in parallel, and the accepted mutants are printed,
those not declared neutral first (`GAP?`); the exit status is `1` when there is one, or an error.

    python3 -I scripts/cplc-mut/run.py [--set default|full|fixed] [--fn NAME]... [--jobs N] [--no-build] [--list]

`default` samples a large table's records (the first and last two, the first of each kind), `full` takes every one,
`fixed` every seventh mutant of `default` on the first three functions, for the gate. The functions are each statement
kind's smallest with a certificate (`default_fns`). Run from `formal/guest` after
`lake exe guest-cert`; a function must be checked in one piece.
"""
import argparse
import concurrent.futures
import glob
import os
import re
import subprocess
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
PACK = os.path.join(ROOT, 'Guest', 'Pack')
OUT = os.path.join(ROOT, '.lake', 'cplc-mut')

# The statement kinds the sample covers, in order: an `ite` (with atoms), a `dispatch`, a `callIf` taken or not, a
# call, a loop helper's tail call, a `match`.
KINDS = ['ite', 'dispatch', 'callIf', 'call', 'loop', 'match']
# a function must be checked in one piece
ONE_PIECE = 1000


def kinds_of(body, out):
    for s in body:
        out.add(s[0])
        if s[0] == 'ite':
            kinds_of(s[2], out), kinds_of(s[3], out)
        elif s[0] == 'match':
            for a in s[2]:
                kinds_of(a, out)
    return out


def default_fns():
    """Each kind's smallest function that has a completeness certificate (the verified emitter's functions have none,
    `Emit/All.lean`'s `onCpl`), each once."""
    sys.path.insert(0, os.path.join(ROOT, 'scripts', 'emit'))
    import gen
    D = gen.load()
    have = set()
    for path in glob.glob(os.path.join(PACK, '*', 'Cplc.lean')):
        have.update(re.findall(r'^namespace LeanVM\.Guest\.Fn\.«([^»]+)»$', open(path).read(), re.M))
    fns = sorted((D['comp'][k]['count'], k) for k in have if k in D['core'] and D['comp'][k]['count'] < ONE_PIECE)
    out = []
    for kind in KINDS:
        for _, k in fns:
            ks = kinds_of(D['core'][k][1], set()) | ({'loop'} if 'loop' in k else set())
            if kind in ks and k not in out:
                out.append(k)
                break
    return out

# ## Reading the generated literals

TOK = re.compile(r'\s*(?:nat_hex%\s*"([0-9a-fA-F]*)"|(data%)|(\d+)|(\+\+)|([\[\]⟨⟩(),])|(\.leaf|\.node)'
                 r'|([A-Za-z_«][\w.«»\']*))')


def tokens(s):
    i, out = 0, []
    while True:
        m = TOK.match(s, i)
        if not m or m.end() == i:
            if s[i:].strip():
                raise ValueError(f'cannot read {s[i:i + 40]!r}')
            return out
        i = m.end()
        h, d, n, cat, p, c, idn = m.groups()
        if h is not None:
            out.append(('n', int(h or '0', 16)))
        elif n is not None:
            out.append(('n', int(n)))
        elif d:
            continue
        elif cat:
            out.append(('++', None))
        elif p:
            out.append(('p', p))
        elif c:
            out.append(('c', c))
        else:
            out.append(('id', idn))


def parse(s, defs):
    """A literal term: numbers, booleans, lists, anonymous constructors, `PTree`s, names of `defs`, `++`."""
    ts, k = tokens(s), 0

    def term():
        nonlocal k
        x = atom()
        while k < len(ts) and ts[k][0] == '++':
            k += 1
            x = x + atom()
        return x

    def seq(close):
        nonlocal k
        xs = []
        while ts[k] != ('p', close):
            xs.append(term())
            if ts[k] == ('p', ','):
                k += 1
        k += 1
        return xs

    def atom():
        nonlocal k
        t, v = ts[k]
        k += 1
        if t == 'n':
            return v
        if t == 'id':
            return {'true': True, 'false': False}.get(v) if v in ('true', 'false') else defs(v)
        if v == '[':
            return seq(']')
        if v == '⟨':
            return tuple(seq('⟩'))
        if v == '(':
            if ts[k][0] == 'c':
                c = ts[k][1]
                k += 1
                x = ('leaf', atom()) if c == '.leaf' else ('node', atom(), atom())
            else:
                x = term()
            assert ts[k] == ('p', ')')
            k += 1
            return x
        raise ValueError(f'unexpected {v!r}')

    return term()


DEF = re.compile(r'noncomputable def (\w+) : [^\n]*:=\n  (?:data% )?(.*?)\n\n', re.S)


def namespace(text, fn):
    ns = rf'LeanVM\.Guest\.Fn\.«{re.escape(fn)}»'
    m = re.search(rf'namespace {ns}\n(.*?)\nend {ns}', text, re.S)
    return m.group(1) if m else None


def pt_items(t, w):
    """A `PTree`'s slots, by key: the slot's raw value (`v + 1`)."""
    out = {}

    def go(t, r, d):
        if t[0] == 'leaf':
            m, j = t[1] >> 64, 0
            while m:
                if m & ((1 << w) - 1):
                    out[r + (j << d)] = m & ((1 << w) - 1)
                m >>= w
                j += 1
        else:
            go(t[1], r, d + 1)
            go(t[2], r | (1 << d), d + 1)

    go(t, 0, 0)
    return out


def fld(x, o, w):
    return (x >> o) & ((1 << w) - 1)


def setf(x, o, w, v):
    return x & ~(((1 << w) - 1) << o) | (v << o)


# ## The certificate's tables: their paths in `CD`, slot widths and fields `(name, offset, width, sentinel kind)`

def cells(k, o, w=16):
    return [(f'c{i}', o + w * i, w, 'cell') for i in range(k)]


ATOM = [('kind', 0, 4, None), *cells(5, 4), ('aux', 84, 20, 'aux'), ('blk', 104, 16, 'blk'),
        *[(f'wit{i}', 120 + 20 * i, 20, 'off1') for i in range(3)], ('hint', 180, 1, None)]
SEG = [('start', 0, 20, 'off'), ('stop', 20, 20, 'off'), ('exit', 40, 4, None), ('tgt', 44, 20, 'off'),
       ('blk', 64, 16, 'blk'), *[(f'n{i}', 80 + 20 * i, 20, None) for i in range(6)], ('used', 200, 1, None)]
CTL = [('kind', 0, 4, None), ('blk', 4, 16, 'blk'), ('anchor', 20, 20, 'off'), ('q', 40, 16, 'cell'),
       ('r', 56, 20, 'off'), ('tgt', 76, 20, 'off'), ('sel', 96, 16, 'cell'), ('base', 112, 20, None),
       ('arm0', 132, 16, 'blk'), *[(f'def{i}', 148 + 20 * i, 20, 'off1') for i in range(3)]]
BLOCK = [('par', 0, 16, 'blk'), ('hi', 16, 16, 'blk'), ('cs', 32, 20, 'off'), ('ce', 52, 20, 'off'),
         ('sa', 72, 20, 'pos'), ('se', 92, 20, 'pos'), ('br', 112, 20, 'pos'), ('kind', 132, 4, None),
         ('arm', 136, 12, None)]
RUN = [('x', 0, 20, 'off'), ('b', 20, 16, 'blk'), ('pv', 36, 16, 'blk')]
LANE = [('bid', 0, 16, 'blk'), ('tag', 16, 6, None), ('r1', 22, 21, 'ref'), ('r2', 43, 21, 'ref')]
VLANE = [('cell', 0, 16, 'cell'), ('sel', 16, 16, None)]
TAGGED = [('tag', 0, 2, None), ('val', 2, 22, 'cell')]

# name: (path, kind, slot width, entries per block, fields)
TABLES = {
    'atoms': ('T.atoms', 'blk', 181, 32, ATOM),
    'segs': ('T.segs', 'pt', 202, 1, SEG),
    'ctls': ('T.ctls', 'pt', 229, 1, CTL),
    'blocks': ('L.blocks', 'pt', 150, 1, BLOCK),
    'runs': ('L.runs', 'pt', 53, 1, RUN),
    'cst': ('cst', 'blk', 128, 32, [('lo', 0, 64, None), ('hi', 64, 64, None)]),
    'wide': ('wide', 'blk', 208, 16, cells(13, 0)),
    'frame': ('frame', 'pt', 24, 1, TAGGED),
    'self': ('self', 'pt', 21, 1, [('v', 0, 21, 'off')]),
    'chain': ('chain', 'pt', 65, 1, [('tgt', 0, 16, 'cell'), ('sel', 16, 16, 'cell'), ('base', 32, 32, None)]),
    'stat': ('stat', 'pt', 136, 1, [('tag', 0, 2, None), ('val', 2, 134, None)]),
    'nx': ('nx', 'pt', 24, 1, TAGGED),
    'jw': ('jw', 'pt', 22, 1, [('k', 0, 3, None), ('r', 3, 18, 'ref')]),
    'xw': ('xw', 'pt', 24, 1, [('v', 0, 24, 'ref')]),
}
SCALARS = [('fs', 'cell'), ('entry', 'off'), ('ff', None), ('L.n', 'off'), ('L.nb', 'blk'), ('L.nr', None),
           ('T.nseg', None)]
KIND_FIELD = {'atoms': 'kind', 'segs': 'exit', 'ctls': 'kind', 'blocks': 'kind', 'frame': 'tag', 'stat': 'tag',
              'nx': 'tag', 'jw': 'k', 'pcs': 'tag', 'vc': 'sel'}

# The checks that read a table first, by the generated theorems' names: a mutant's conjunction starts with them.
FIRST = {'atoms': 'rows skel cplc', 'segs': 'seg skel', 'ctls': 'skel cplc seg', 'blocks': 'layout skel cplc',
         'runs': 'layout cplc', 'cst': 'rows cplc', 'wide': 'rows cplc', 'frame': 'skel cplc', 'self': 'tabs cplc',
         'chain': 'skel cplc seg', 'stat': 'tabs cplc seg', 'nx': 'tabs cplc', 'jw': 'cplc', 'xw': 'cplc',
         'pcs': 'cplc seg', 'vc': 'vc skel', 'ends': 'skel'}

# ## What the family's checks leave free, by design: an accepted mutant whose every change is one of these is
# declared soundness-neutral. Each rule takes the function, the table, the key and the record before and after.

# The control statement fields each kind's checks read (`Check.lean`'s `callIn`, `tabIn` and rules, `Seg.lean`'s
# `exitOk`, `Skel.lean`'s `skStep`); `arm0` is a call's callee index (`cCallee`).
CTL_READ = {1: 'kind blk anchor sel', 2: 'kind blk anchor sel tgt base', 3: 'kind blk anchor q r tgt arm0',
            4: 'kind blk anchor q r tgt sel base', 5: 'kind blk anchor q r tgt sel arm0', 6: 'kind blk anchor sel',
            7: 'kind blk', 8: 'kind blk anchor'}
# The lane tags whose rule reads `r2` (`instrOk`; a jump's `w2`).
R2_TAGS = {13, 14, 22, 24, 25, 30, 32, 41, 42}


def diff(old, new, fields):
    return [n for n, o, w, _ in fields if fld(old, o, w) != fld(new, o, w)]


def const_fact(f, r):
    """The constant fact a reference names, `(cell, word)`: the atom at position `r - 1` (`cstEq`), or none."""
    x = f.recs['atoms'].get(r - 1, 0) if r else 0
    return ((fld(x, 4, 16), f.recs['cst'].get(fld(x, 84, 20), 0)) if fld(x, 0, 4) == 1 else
            (fld(x, 36, 16), 1) if fld(x, 0, 4) == 6 else None)


def stat_const(f, fact):
    s = f.recs['stat'].get(fact[0], 0) if fact else 0
    return s & 3 == 2 and s >> 2 == fact[1]


def same_const(f, a, b):
    """References `a`, `b` name one constant fact: two atoms of one cell and word, or one and the fixed cell's."""
    fa, fb = const_fact(f, a), const_fact(f, b)
    return (fa is not None and fa == fb) or (not a and stat_const(f, fb)) or (not b and stat_const(f, fa))


def lane_rule(f, k, old, new):
    if k >= f.scal['L.n']:
        return 'a lane past the code: `pcRun` reads one lane per offset'
    t, d = fld(old, 16, 6), diff(old, new, LANE)
    for r, o, tags in (('r1', 22, (1, 2, 14)), ('r2', 43, (13, 24))):
        if d == [r] and t in tags and same_const(f, fld(old, o, 21), fld(new, o, 21)):
            return 'another reference to the same constant fact (`cstEq`)'
    if t == 0 and d and set(d) <= {'r1', 'r2'}:
        return 'tag 0 reads no reference'
    if d == ['r2'] and t not in R2_TAGS:
        return f'tag {t} reads no r2'
    if d == ['tag'] and {t, fld(new, 16, 6)} == {1, 2}:
        return 'tags 1 and 2 are one rule (`instrOk`\'s `set`)'
    if d == ['tag'] and {t, fld(new, 16, 6)} == {41, 42}:
        return ('41 and 42 differ only in `jw`\'s check of the condition cell, which `segOk` makes of every jump that '
                'runs (`exitOk`: `nz`, or the selector the skeleton checks; inside a segment `zc`)')
    if t in (41, 42) and set(d) <= {'r1', 'r2'} and all(
            fld(old, o, 3) == fld(new, o, 3) and fld(old, o, 3) in (0, 1, 6) for n, o in (('r1', 22), ('r2', 43))
            if n in d):
        return '`cellK` of kind 0, 1 or 6 reads no reference'
    return None


def jumps(f):
    return sum(1 for v in f.lanes['pcs'].values() if fld(v, 16, 6) == 41)


def rule(f, t, k, old, new):
    """Why changing record or lane `k` of table `t` from `old` to `new` cannot matter, or `None`."""
    if t == 'pcs':
        return lane_rule(f, k, old, new)
    d = diff(old, new, fields_of(t))
    if t == 'atoms' and not fld(new, 0, 4) and fld(new, 104, 16) in (0, fld(old, 104, 16)):
        return 'an atom row of kind none, in its block or none: it files no fact, so the checks only lose one'
    if t == 'atoms' and d == ['aux'] and fld(old, 0, 4) in (1, 9) and len({
            f.recs['cst' if fld(old, 0, 4) == 1 else 'wide'].get(fld(x, 84, 20), 0) for x in (old, new)}) == 1:
        return 'the constant or `KECCAK` inputs read at the new `aux` are the old ones'
    if t in ('cst', 'wide') and k > max(f.recs[t], default=-1):
        return 'past the last entry: read at a row\'s `aux`, whose word `constRowOk` or `keccakRowOk` compares'
    if t == 'atoms' and set(d) <= {'wit0', 'wit1', 'wit2'}:
        return 'the soundness family\'s witnesses: the completeness checks read none'
    if t == 'atoms' and d == ['hint']:
        return 'the selector hint (`atomStep`): naming a selector only lets a later `match` or `dispatch` select on it'
    if t == 'ctls' and set(d) <= {'def0', 'def1', 'def2'}:
        return 'the soundness family\'s defining offsets: the completeness checks read none'
    if t == 'ctls' and old and not set(d) & set(CTL_READ.get(fld(old, 0, 4), 'kind').split()):
        return f'fields a control statement of kind {fld(old, 0, 4)} has no check read'
    if t == 'segs' and k >= f.scal['T.nseg']:
        return 'past the segments\' count: the walks end with every segment read and none after'
    if t == 'segs' and d == ['tgt'] and fld(old, 40, 4) in (5, 6, 7, 8):
        return 'a table jump\'s, return\'s or tail call\'s exit reads no target'
    if t == 'segs' and d == ['used'] and fld(old, 40, 4) != 5:
        return 'the used bit of a segment whose exit is no table jump: `exitOk` and `closeArmB` read it at one only'
    if t == 'ctls' and d == ['arm0'] and not any(fld(v, 16, 6) == 23 and fld(v, 22, 21) == k + 1
                                                 for v in f.lanes['pcs'].values()):
        return 'a call\'s callee index is read by a lane of tag 23 naming the call, and none does'
    if t == 'self':
        return ('`selfRun` checks each row against the callee entered at the entry it names, which a lane of tag 23 '
                'compares with its call\'s target')
    if t == 'jw' and (fld(old, 0, 3), fld(new, 0, 3)) == (1, 2) and stat_const(f, const_fact(f, fld(new, 3, 18) + 1)):
        return 'the condition cell in `K` by its constant atom instead of the fixed cell'
    if t == 'vc' and d == ['sel']:
        return 'the selector hint (`vlane`): an index names nothing until an atom or a return names it on the path'
    if t == 'blocks' and k >= f.scal['L.nb'] or t == 'runs' and k >= f.scal['L.nr']:
        return 'past the layout\'s count, which every read compares with'
    if t == 'jw' and (k >= jumps(f) or d == ['r'] and fld(old, 0, 3) in (0, 1, 6)):
        return 'unread: `jw` is read at a jump\'s ordinal, its reference for kinds 2 to 5'
    if t == 'xw' and fld(f.lanes['pcs'].get(k, 0), 16, 6) != 13:
        return 'unread: `xw` is read at an offset of tag 13'
    if t == 'frame' and not any(fld(c, 0, 4) in (3, 4, 5) and i == k // f.scal['ff']
                                for i, c in f.recs['ctls'].items()):
        return 'unread: a frame row is a call\'s'
    return None


# Accepted mutants triaged by hand, by function and field (`table[key].field`): a field the instruction's rule does
# not read.
TRIAGED = {
    ('verify_keccak_loop1', 'pcs[14].r1'): 'tag 29 into a next-frame header cell (`nx` tag 2) reads no reference',
    ('verify_keccak_loop1', 'pcs[15].r1'): 'tag 29 into a next-frame header cell (`nx` tag 2) reads no reference',
}


def neutral(f, m):
    if m.field and (f.name, m.desc.split(' :=')[0]) in TRIAGED:
        return TRIAGED[f.name, m.desc.split(' :=')[0]]
    if m.over.get('pcs++', '').startswith('['):
        return 'lanes past the code: `pcRun` reads one lane per offset'
    if m.table == 'ff' and not any(fld(c, 0, 4) in (3, 4, 5) for c in f.recs['ctls'].values()):
        return 'no call: the frame rows are read for calls only'
    rs = [rule(f, m.table, k, o, n) for k, (o, n) in m.changes.items()] if m.changes else [None]
    return None if None in rs else '; '.join(dict.fromkeys(rs))


class Fn:
    """A function's certificate, read from its pack."""

    def __init__(self, name):
        for path in sorted(glob.glob(os.path.join(PACK, '*', 'Cplc.lean'))):
            ns = namespace(open(path).read(), name)
            if ns is not None:
                break
        else:
            sys.exit(f'no certificate of {name}')
        self.name, self.dir = name, os.path.dirname(path)
        src = {k: v for k, v in DEF.findall(ns)}
        src.update(DEF.findall(namespace(open(os.path.join(self.dir, 'Layout.lean')).read(), name) + '\n\n'))
        cache = {}

        def defs(n):
            if n not in cache:
                cache[n] = parse(src[n], defs)
            return cache[n]

        # the family's checks: the theorems of its `Layout`, `CplcOk*` and `CplcSk*` modules on the certificate
        self.thms, imps = [], set()
        for path in sorted(glob.glob(os.path.join(self.dir, '*.lean'))):
            if re.fullmatch(r'(Layout|CplcOk\d*|CplcSk(?:\d+|Fn)?)\.lean', os.path.basename(path)):
                text = open(path).read()
                body = namespace(text, name)
                if body:
                    imps |= set(re.findall(r'^public import (\S+)$', text, re.M))
                    self.thms += THM.findall(body)
        self.imports = sorted(i for i in imps if not re.search(r'\.(CplcOk\d*|CplcSk(?:\d+|Fn)?)$', i))
        sxs = {sx for _, st in self.thms for sx in sx_texts(st)}
        if len(sxs) != 1:
            sys.exit(f'{name}: no one skeleton context')
        self.sxText = sxs.pop()
        lean = lambda *p: os.path.join(ROOT, 'Guest', *p)
        self.sx = dict(zip(SX_ARGS, split_args(self.sxText[len(SX_HEAD):-1], ' ')))
        cd = dict(zip(struct_fields(lean('BytecodeLevel', 'CompletenessCerts', 'Check.lean'), 'CD'), defs('cplc')))
        L = dict(zip(struct_fields(lean('Local', 'Layout.lean'), 'Layout'), defs('layout')))
        T = dict(zip(struct_fields(lean('Local', 'Tables.lean'), 'Tables'), defs('tables')))
        trees = {**cd, **{f'L.{k}': v for k, v in L.items()}, **{f'T.{k}': v for k, v in T.items()}}
        self.scal = {k: trees[k] for k in ('fs', 'main', 'entry', 'ff', 'L.n', 'L.nb', 'L.nr', 'T.nseg')}
        self.pcs, self.vc, self.ends = T['pcs'], defs('cplcVc'), defs('cplcEnds')
        self.ni, self.nxl = int(self.sx['ni']), self.sx['nx']
        self.recs = {}
        for t, (path, kind, w, b, _) in TABLES.items():
            raw = pt_items(trees[path], w * b + 1 if kind == 'blk' else w)
            if kind == 'blk':
                self.recs[t] = {k * b + j: fld(v - 1, w * j, w) for k, v in raw.items() for j in range(b)
                                if fld(v - 1, w * j, w)}
            else:
                self.recs[t] = {k: v - 1 for k, v in raw.items()}
        self.lanes = {'pcs': {i: fld(c, 64 * j, 64) for k, c in enumerate(self.pcs) for j in range(64)
                              for i in [64 * k + j] if fld(c, 64 * j, 64)},
                      'vc': {(g * 32 + b) * 128 + j: fld(x, 32 * j, 32) for g, bs in enumerate(self.vc)
                             for b, x in enumerate(bs) for j in range(128) if fld(x, 32 * j, 32)}}
        blk0 = self.recs['blocks'].get(0, 0)
        n, nb = self.scal['L.n'], self.scal['L.nb']
        self.sent = {'off': [n, n + 1], 'off1': [n + 1, n + 2], 'pos': [fld(blk0, 92, 20), fld(blk0, 92, 20) + 1],
                     'blk': [nb, nb + 1], 'cell': [self.scal['fs'], self.scal['fs'] + 1], 'aux': [],
                     'ref': [len(self.recs['atoms']) + 1, len(self.recs['ctls']) + 1, nb]}


THM = re.compile(r'theorem (\w+) :\s*((?:(?!:=).)*?) = true := by decide \+kernel', re.S)

SX_HEAD = '(BytecodeLevel.CompletenessCerts.sxOf '
SX_ARGS = ['D', 'acs', 'main', 'V', 'f', 'cf', 'C', 'fs', 'P', 'vc', 'nx', 'ni', 'np']


def sx_texts(s):
    """The skeleton's contexts `(BytecodeLevel.CompletenessCerts.sxOf …)` in a statement."""
    out, i = [], s.find(SX_HEAD)
    while i >= 0:
        depth = 0
        for j in range(i, len(s)):
            depth += (s[j] in '([⟨{') - (s[j] in ')]⟩}')
            if depth == 0:
                break
        out.append(s[i:j + 1])
        i = s.find(SX_HEAD, j)
    return out


def struct_fields(path, name):
    """The fields of structure `name` in `path`, in order."""
    m = re.search(rf'^structure {name} where\n(.*?)\n\n', open(path).read(), re.S | re.M)
    body = re.sub(r'/--.*?-/', '', m.group(1), flags=re.S)
    return [n for line in body.split('\n') if ':' in line for n in line.split(':')[0].split()]


def split_args(s, sep=','):
    """The top-level arguments of an anonymous constructor's text (`sep` ','), or of an application's (' ')."""
    out, depth, cur = [], 0, ''
    for ch in s:
        if ch in '([⟨{':
            depth += 1
        elif ch in ')]⟩}':
            depth -= 1
        if (ch.isspace() if sep == ' ' else ch == sep) and depth == 0:
            out.append(cur.strip())
            cur = ''
        else:
            cur += ch
    return [a for a in out + [cur.strip()] if a]


# ## Mutants: a description, the overrides of `CD`'s fields and of the value table, ends, next frame and count

class Mutant:
    """`changes` maps each record or lane changed to its value before and after (`0` for none); `field` names the
    one field changed, else `None` (a record operation)."""

    def __init__(self, table, op, desc, over=None, ends=None, nxl=None, ni=None, changes=None, field=None):
        self.table, self.op, self.desc, self.over = table, op, desc, over or {}
        self.ends, self.nxl, self.ni, self.changes, self.field = ends, nxl, ni, changes or {}, field


def values(v, w, sent):
    cs = [v + 1, v - 1, 0, (1 << w) - 1, *sent]
    return [c for i, c in enumerate(cs) if 0 <= c < (1 << w) and c != v and c not in cs[:i]]


def sample(keys, kind, mode):
    keys = sorted(keys)
    if mode == 'full' or len(keys) <= 12:
        return keys
    pick = set(keys[:2] + keys[-2:])
    seen = set()
    for k in keys:
        if kind(k) not in seen:
            seen.add(kind(k))
            pick.add(k)
    return sorted(pick)


def table_writes(f, t, recs):
    """The overrides writing records `recs` (`key: value`, `0` for none) into table `t`; `None` if a value does
    not fit its slot."""
    if t in ('pcs', 'vc'):
        return {'#' + t: recs}
    path, kind, w, b, _ = TABLES[t]
    if kind == 'blk':
        blocks = {}
        for k, v in recs.items():
            blk = blocks.get(k // b)
            if blk is None:
                blk = sum(f.recs[t].get(k // b * b + j, 0) << (w * j) for j in range(b))
            blocks[k // b] = setf(blk, w * (k % b), w, v)
        return {path: [(w * b + 1, k, x + 1 if x else 0) for k, x in sorted(blocks.items())]}
    if any(v + 1 >= 1 << w for v in recs.values()):
        return None
    return {path: [(w, k, v + 1 if v else 0) for k, v in sorted(recs.items())]}


def record_ops(t, recs, kindf, mode, gar):
    """Drop, duplicate (shifting the rest, or over the next), swap with the next, replace by a later record of its
    kind, append past the end, garbage
    (`gar`) past the end, drop the last: `(op, description, records written)`."""
    keys = sorted(k for k, v in recs.items() if v)
    if not keys:
        return
    N = keys[-1] + 1
    for k in sample(keys, kindf, mode):
        yield 'drop', f'{t}[{k}] dropped', {k: 0}
        yield 'dup', f'{t}[{k}] duplicated, the rest shifted', {j + 1: recs.get(j, 0) for j in range(k, N)}
        yield 'dup-over', f'{t}[{k}] copied over {t}[{k + 1}]', {k + 1: recs[k]}
        yield 'swap', f'{t}[{k}] and {t}[{k + 1}] swapped', {k: recs.get(k + 1, 0), k + 1: recs[k]}
        j = next((j for j in keys if j > k + 1 and kindf(j) == kindf(k) and recs[j] != recs[k]), None)
        if j is not None:
            yield 'same', f'{t}[{k}] := {t}[{j}], of its kind', {k: recs[j]}
    yield 'append', f'{t}[{N}] := {t}[{N - 1}], past the end', {N: recs[N - 1]}
    yield 'garbage', f'{t}[{N}] := garbage, past the end', {N: gar}


def fields_of(t):
    return TABLES[t][4] if t in TABLES else LANE if t == 'pcs' else VLANE


def mutants(f, mode):
    out = []

    def add(t, op, desc, over, **kw):
        if over is not None:
            out.append(Mutant(t, op, desc, over, **kw))

    def change(t, recs, op, desc, ws, field=None):
        ch = {k: (recs.get(k, 0), v) for k, v in ws.items() if recs.get(k, 0) != v}
        if ch:
            add(t, op, desc, table_writes(f, t, {k: v for k, (_, v) in ch.items()}), changes=ch, field=field)

    for name, sk in SCALARS:
        v = f.scal[name]
        for c in values(v, 20, f.sent.get(sk, [])):
            add(name, 'count', f'{name} := {c} (was {v})', {name: str(c)})
    add('main', 'flip', f'main := {not f.scal["main"]}', {'main': str(not f.scal['main']).lower()})
    for t in [*TABLES, 'pcs', 'vc']:
        if t in TABLES:
            _, kind, w, _, _ = TABLES[t]
            recs, gar = f.recs[t], (1 << w) - (1 if kind == 'blk' else 2)
            keys = list(recs)
        else:
            recs, gar = f.lanes[t], (1 << (64 if t == 'pcs' else 32)) - 1
            keys = range(f.scal['L.n'] if t == 'pcs' else max(recs, default=-1) + 1)
        kfield = next((x for x in fields_of(t) if x[0] == KIND_FIELD.get(t)), None)
        kindf = (lambda k: fld(recs.get(k, 0), kfield[1], kfield[2])) if kfield else (lambda k: 0)
        for k in sample(keys, kindf, mode):
            r = recs.get(k, 0)
            for fname, o, w, sk in fields_of(t):
                for c in values(fld(r, o, w), w, f.sent.get(sk, [])):
                    desc = f'{t}[{k}].{fname} := {c} (was {fld(r, o, w)})'
                    change(t, recs, fname, desc, {k: setf(r, o, w, c)}, fname)
        for op, desc, ws in record_ops(t, recs, kindf, mode, gar):
            change(t, recs, op, desc, ws)
    add('pcs', 'garbage', 'pcs: a chunk of garbage past the end', {'pcs++': '[2 ^ 4096 - 1]'})
    add('pcs', 'truncate', 'pcs: its last chunk dropped', {'pcs++': 'drop'})
    for i, e in enumerate(f.ends):
        for c in values(e, 20, f.sent['pos']):
            add('ends', 'pos', f'ends[{i}] := {c} (was {e})', {}, ends=f.ends[:i] + [c] + f.ends[i + 1:])
        add('ends', 'drop', f'ends[{i}] dropped', {}, ends=f.ends[:i] + f.ends[i + 1:])
        add('ends', 'dup', f'ends[{i}] duplicated', {}, ends=f.ends[:i + 1] + f.ends[i:])
    add('ends', 'append', 'ends: a last one past the body', {}, ends=f.ends + [f.sent['pos'][0]])
    for c in values(f.ni, 20, []):
        add('ni', 'count', f'ni := {c} (was {f.ni})', {}, ni=c)
    add('nxl', 'append', 'nx: a cell appended', {}, nxl=f'{f.nxl} ++ [{f.scal["fs"]}]')
    return out


# ## The Lean files

def lean_list(xs):
    return '[' + ', '.join(str(x) for x in xs) + ']'


def d_expr(f, m):
    """`CD`'s mutant, as overrides of `cplc`'s fields."""
    top, sub = [], {'L': [], 'T': []}
    for k, v in m.over.items():
        if k.startswith('#'):
            continue
        if k == 'pcs++':
            sub['T'].append(f'pcs := {"cplc.T.pcs.dropLast" if v == "drop" else "cplc.T.pcs ++ " + v}')
            continue
        val = v if isinstance(v, str) else writes(f'cplc.{k}', v)
        (sub[k[0]] if k[:2] in ('L.', 'T.') else top).append(f'{k.split(".")[-1]} := {val}')
    if '#pcs' in m.over:
        chunks = list(f.pcs)
        for i, v in m.over['#pcs'].items():
            while i // 64 >= len(chunks):
                chunks.append(0)
            chunks[i // 64] = setf(chunks[i // 64], 64 * (i % 64), 64, v)
        sub['T'].append(f'pcs := {lean_list(hex(c) for c in chunks)}')
    for s in ('L', 'T'):
        if sub[s]:
            top.append(f'{s} := {{ cplc.{s} with {", ".join(sub[s])} }}')
    return f'{{ cplc with {", ".join(top)} }}' if top else 'cplc'


def writes(base, ws):
    for w, k, raw in ws:
        base = f'(M.setRaw {w} {base} {k} {hex(raw)})'
    return base


def vc_expr(f, m):
    if '#vc' not in m.over:
        return 'cplcVc'
    vc = [list(g) for g in f.vc]
    for u, v in m.over['#vc'].items():
        i = u >> 7
        while i >> 5 >= len(vc):
            vc.append([])
        while (i & 31) >= len(vc[i >> 5]):
            vc[i >> 5].append(0)
        vc[i >> 5][i & 31] = setf(vc[i >> 5][i & 31], 32 * (u & 127), 32, v)
    return '[' + ', '.join(lean_list(hex(x) for x in g) for g in vc) + ']'


def conj(f, m, D, V, E, X, I):
    first = FIRST.get(m.table, '').split() if m else []
    names = sorted([n for n, _ in f.thms] + ['pins'], key=lambda n: next(
        (i for i, p in enumerate(first) if n.startswith(p)), len(first)))
    return ' && '.join(f'k_{n} {D} {V} {E} {X} {I}' for n in names)


HEAD = """set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option linter.all false

namespace CplcMut
open LeanVM.Guest.Packed
/-- `t` with key `k`'s slot of `w` bits holding `s` (`v + 1` for the value `v`, `0` for none). -/
noncomputable def M.setRaw (w : ℕ) (t : PTree) (k s : ℕ) : PTree := PTree.set w t k (s + 2 ^ w - 1)
end CplcMut
"""

ARGS = '(D : CD) (V : List (List ℕ)) (E nx : List ℕ) (ni : ℕ)'


def check_defs(f):
    """The family's checks as functions of the certificate, value table, arms' ends, next frame's cells and
    instruction count; `k_pins` the theorems pinning the last two (`ni_ok`, `nx_ok`)."""
    sx = dict(f.sx, D='D', vc='V', nx='nx', ni='ni')
    out = ['open LeanVM.Guest BytecodeLevel.CompletenessCerts CplcMut', '',
           f'noncomputable def mSx {ARGS} : SX := {SX_HEAD}{" ".join(sx.values())})']
    for n, st in f.thms:
        st = re.sub(r'\bcplcEnds\b', 'E', re.sub(r'\bcplcVc\b', 'V', st.replace(f.sxText, '(mSx D V E nx ni)')))
        st = re.sub(r'\bcplc\b', 'D', re.sub(r'\blayout\b', 'D.L', st))
        out.append(f'noncomputable def k_{n} {ARGS} : Bool :=\n  {" ".join(st.split())}')
    out.append(f'noncomputable def k_pins {ARGS} : Bool :=\n  Nat.beq code.chunks.flatten.length ni && '
               'BytecodeLevel.nextCells cert.locs fs (BytecodeLevel.tailArgsL core) == nx')
    return '\n'.join(out) + '\n'


def write_files(f, ms, per):
    ns = f'LeanVM.Guest.Fn.«{f.name}»'
    files = []
    for c in range(0, max(len(ms), 1), per):
        lines = [f'import {i}' for i in f.imports] + ['', *HEAD.split('\n'), f'namespace {ns}',
                                                    *check_defs(f).split('\n')]
        where = {}
        if c == 0:
            whole = conj(f, None, 'cplc', 'cplcVc', 'cplcEnds', f.nxl, f.ni)
            lines.append(f'example : ({whole}) = true := by decide +kernel')
            where[len(lines)] = None
        for i, m in enumerate(ms[c:c + per], c):
            E = lean_list(m.ends) if m.ends is not None else 'cplcEnds'
            X = f'({m.nxl})' if m.nxl is not None else f.nxl
            I = m.ni if m.ni is not None else f.ni
            lines.append(f'-- {i}: {m.desc}')
            lines.append(f'example : (let D := {d_expr(f, m)}; let V := {vc_expr(f, m)}; '
                         f'{conj(f, m, "D", "V", E, X, I)}) = false := by decide +kernel')
            where[len(lines)] = i
        lines.append(f'end {ns}\n')
        path = os.path.join(OUT, f'{f.name}_{c // per}.lean')
        files.append((path, where))
        text = '\n'.join(lines)
        with open(path, 'w') as h:
            h.write(text)
    return files


def run_file(path, mem):
    p = subprocess.run(['bash', '-c', f'ulimit -v {mem * 1024 * 1024}; exec lake env lean -j1 "$0"', path], cwd=ROOT,
                       capture_output=True, text=True)
    return p.returncode, p.stdout + p.stderr


ERR = re.compile(r'^(.*?\.lean):(\d+):\d+: error: ?(.*)$')


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument('--set', choices=['default', 'full', 'fixed'], default='default')
    ap.add_argument('--fn', action='append')
    ap.add_argument('--jobs', type=int, default=8)
    ap.add_argument('--mem', type=int, default=40, help='GB of address space per lean process')
    ap.add_argument('--per', type=int, default=80, help='mutants per file')
    ap.add_argument('--no-build', action='store_true')
    ap.add_argument('--list', action='store_true', help='print the mutants, check nothing')
    a = ap.parse_args()
    names = a.fn or default_fns()
    fns = [Fn(n) for n in (names[:3] if a.set == 'fixed' and not a.fn else names)]
    if not a.no_build and not a.list:
        mods = sorted({i for f in fns for i in f.imports})
        subprocess.run(['python3', '-I', '../lake-build.py', '.', *mods, '--jobs', str(a.jobs), '--mem', '24'],
                       cwd=ROOT, check=True)
    os.makedirs(OUT, exist_ok=True)
    for old in glob.glob(os.path.join(OUT, '*.lean')):
        os.remove(old)
    jobs, ms = [], {}
    for f in fns:
        ms[f.name] = mutants(f, 'default' if a.set == 'fixed' else a.set)
        if a.set == 'fixed':
            ms[f.name] = ms[f.name][::7]
        if a.list:
            for i, m in enumerate(ms[f.name]):
                print(f'{f.name} {i}: {m.desc}')
            continue
        jobs += [(f, p, w) for p, w in write_files(f, ms[f.name], a.per)]
    if a.list:
        return
    bad, acc, rej = [], [], 0
    with concurrent.futures.ThreadPoolExecutor(a.jobs) as ex:
        for (f, path, where), (rc, out) in zip(jobs, ex.map(lambda j: run_file(j[1], a.mem), jobs)):
            errs = {}
            for line in out.split('\n'):
                e = ERR.match(line)
                if e and os.path.basename(e.group(1)) == os.path.basename(path):
                    errs.setdefault(int(e.group(2)), e.group(3))
            # an error outside the examples, or one of an example that is not `decide`'s verdict, voids the file
            void = [(ln, msg) for ln, msg in sorted(errs.items())
                    if where.get(ln) is None or not msg.startswith('Tactic `decide` proved that the proposition')]
            if void or (rc and not errs):
                bad.append(f'{os.path.basename(path)}: ' + ('; '.join(f'{ln}: {msg}' for ln, msg in void[:3])
                                                           or out[-2000:]))
                continue
            acc += [(f, ms[f.name][where[ln]], where[ln]) for ln in sorted(errs)]
            rej += sum(1 for i in where.values() if i is not None) - len(errs)
    gaps = [(f, m, i) for f, m, i in acc if not neutral(f, m)]
    n = sum(len(v) for v in ms.values())
    print(f'{n} mutants of {len(fns)} functions: {rej} rejected, {len(acc)} accepted, {len(gaps)} not declared '
          f'neutral, {n - rej - len(acc)} in files that failed')
    for f, m, i in gaps:
        print(f'GAP? {f.name} {i}: {m.desc}')
    for f, m, i in acc:
        if neutral(f, m):
            print(f'neutral {f.name} {i}: {m.desc} ({neutral(f, m)})')
    for b in bad:
        print(f'ERROR {b}')
    sys.exit(1 if gaps or bad else 0)


if __name__ == '__main__':
    main()
