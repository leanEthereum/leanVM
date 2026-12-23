"""The core route's checks of each function on it (`route.py`): `Gen/<pack>/Core.lean`, its core data
(`CoreMode.CFun`: its frame walk, alignment context, heap certificate, core function, advice entry, powers and
promised cells) and the kernel's checks tying them to its mode certificate (`CoreMode.CoreOk`), hence its frame
interface (`Mode.FnSpecC`), then its core data the deployed guest's (`CoreMode.CfOk`, the route data, written as a
module `Gen/<pack>/Route.lean` and merged into `Core`'s, which it alone imports: one module's imports paid). A heap
check with calls or loops is the lean items' (`heaploc.py`: `GenHL/`), but for `heaploc.HEAPC`'s functions, whose
`heapOkC` is one kernel evaluation or `callc.py`'s windows (`GenW/<fn>/`); a body longer than `SPLIT` statements has its
longest passes checked as declarations of their own (the kernel's memory goes by declaration). A pack with many checks
of long functions (`SPLIT_N`) has its core data in `Gen/<pack>/Defs.lean` and its independent checks in windows
(`CoreW<i>`, `RouteW<i>`), which build side by side; its `Core` and `Route` assemble them.
Usage: python3 -I scripts/core-mode/core.py [--check]  (with `CORE_MODE_CACHE` as for `heap.py`)"""
import os, re, sys, glob, collections
HERE = os.path.dirname(os.path.abspath(__file__))
# `CoreMode.constTS`' bitset of the cheap residuals' range-check bounds passes the default digit limit
sys.set_int_max_str_digits(0)
sys.path.insert(0, HERE)
sys.path.append(os.path.join(HERE, '..'))
import genfiles  # noqa: E402
import packed  # noqa: E402
import route, heap  # noqa: E402
import coreir  # noqa: E402
import callc  # noqa: E402
import heaploc  # noqa: E402

GUEST = route.GUEST
GEN = os.path.join(GUEST, 'CoreMode', 'Gen')
HEADER = genfiles.header('core-mode/core.py')


def index(pattern, files):
    """Each match's first group to the module (path under `LeanVM/`) whose text has it."""
    out = {}
    for f in files:
        mod = 'LeanVM.' + os.path.relpath(f, os.path.dirname(GUEST))[:-5].replace(os.sep, '.')
        for m in re.finditer(pattern, open(f, encoding='utf-8').read(), re.M):
            out[m.group(1)] = mod
    return out


def quote(mod):
    """A module name with `«»` around a pack or function component that needs it."""
    return '.'.join(('«%s»' % p) if not p.startswith('«') and (p[0].isdigit() or
                                    not re.fullmatch(r'[A-Za-z_][A-Za-z_0-9]*', p) or re.fullmatch(r'P\d+', p))
                    else p for p in mod.split('.'))


# a function's frame walk checked whole, the function with frame runs: decided here with the route's checks of its
# states, one walk (`CoreMode.frameCoreK`, `core_frame`), its facts read back (`frameCore_spec`)
FRAME_K = 'CoreMode.frameCoreK cfun frameSl funC.res code.chunks'
FRAME_S = '(CoreMode.frameCore_spec frameSO.1 frameSO.2 core_frame)'


def frame_term(mod, k):
    """The frame walk's acceptance from its module: a long function's windows chained, one check, or for a function
    with frame runs (`coreir.frame_runs`, `frame_gen.py`'s `whole`) the walk decided here."""
    if '.FrameL' in mod:
        return '⟨by decide +kernel, by decide +kernel, frameAcc⟩'
    if coreir.frame_runs(heap.CORE[k][1]):
        return f'CoreMode.frameAcc_of (by decide +kernel) {FRAME_S}.1'
    return 'CoreMode.frameAcc_of (by decide +kernel) frameOk'


def frame_whole(frame):
    """The frame walk decided here (`frame_term`), not in windows."""
    return FRAME_S in frame


def pair_mod(g, n):
    """The module of function `n`'s pairing in pack `g`: the pack's, or a long function's own (windows)."""
    if os.path.exists(os.path.join(GEN, g, n, 'Ok.lean')):
        return 'LeanVM.Guest.CoreMode.Gen.%s.%s.Ok' % (g, n)
    return genfiles.pack_module('CoreMode.GenPair', g)


# a body of more statements (nested ones included) than `SPLIT` has its longest passes over the body checked apart
# (`verify_tables`' and `verify_sig_lean_sphincs`': a module's memory is its heaviest declaration's)
# (`shapeOk_of`, `honB_of`): the kernel's memory goes by declaration, not by module
SPLIT = 5000
# a heap certificate in residual lists has each list's families checked apart, at the generator's hints; one of more
# lists than `RES_SPLIT` makes its function `big`
RES_SPLIT = 8
# a heap certificate's one list of residuals has its families checked at the generator's hints (`CoreMode.resFamTH`,
# the disjunct that holds tried first) in slices (`CoreMode.sliceAll`) of weight at most `RES_B`, few: each slice builds
# the body's tries and index once (`CoreMode.rcTK`, `constTS`, `AtomIx.of`), and the kernel's memory grows over one
# evaluation with the residuals' weight; a residual a range check or a top-level selector bounds (`cheap_res`) is two
# lookups in the tries, of weight `1 / RES_CHEAP`
RES_B, RES_CHEAP = 16, 32
# a body of more statements than `HON_SPLIT` has its honest valuation's parts checked apart (`honB_of`): in one
# evaluation its route check is the heaviest declaration of its module
HON_SPLIT = 2000


def nstmts(body):
    """The statements of a core body, nested ones included."""
    t = 0
    for s in body:
        t += 1
        if s[0] == 'ite':
            t += nstmts(s[2]) + nstmts(s[3])
        elif s[0] == 'match':
            t += sum(nstmts(a) for a in s[2])
    return t


def long_body(k):
    return nstmts(heap.CORE[k][1]) > SPLIT


def loop_windows(k):
    """A long loop helper's passes go in windows (`CoreMode/LoopWin.lean`) where its body before the tail call holds
    atoms, calls, branches and `match`es only (`CoreMode.isBW`) and takes no frame run's address (`CoreMode.winP`);
    another one's are checked whole."""
    def sub(body):
        for s in body:
            yield s
            for b in ((s[2], s[3]) if s[0] == 'ite' else s[2] if s[0] == 'match' else ()):
                yield from sub(b)
    ss = list(sub(heap.CORE[k][1][:-2]))
    return (all(s[0] in ('a', 'call', 'ite', 'match') for s in ss) and
            not any(s[0] == 'a' and s[1][0] == 'frameAddr' for s in ss))


# each pack's `DataC` text, read once
_DATAC = {}


def datac_of(k, po):
    """The text of `k`'s namespace in its pack's `DataC` (`GenDataC/`, a loop helper's `GenDataLC/`), or ''."""
    for sub in ('GenDataC', 'GenDataLC'):
        f = genfiles.pack_path(os.path.join(GUEST, 'CoreMode', sub), po[k][0])
        if f not in _DATAC:
            # the lists `callc.py` writes `data% [...]` (`Guest/DataLit.lean`) read as the literals
            _DATAC[f] = open(f, encoding='utf-8').read().replace('data% ', '') if os.path.exists(f) else ''
        s = _DATAC[f]
        i = s.find('namespace LeanVM.Guest.Fn.«%s»\n' % k)
        if i >= 0:
            j = s.find('\nend LeanVM.Guest.Fn.«%s»' % k, i)
            return s[i:j if j > 0 else len(s)]
    return ''


def res_chunks(k, po):
    """The residual lists of `k`'s heap certificate (`hcert.res`'s `List.flatten [res0, res1, ...]` in its pack's
    `DataC`), or none."""
    m = re.search(r'\n  res := \(List\.flatten \[([^\]]*)\]\)\n', datac_of(k, po))
    if not m:
        return []
    return [x.strip() for x in m.group(1).split(',')]


def res_items(k, po, name=None):
    """The residuals of `k`'s heap certificate when they are one list literal (`hcert.res := [...]`), or of its residual
    list `name` (`def name`, a chunk of `res`), as texts, else none."""
    s = datac_of(k, po)
    # a residual list `name` is `callc.py`'s `noncomputable def name : …`
    m = re.search((r'\bdef %s : List CoreMode\.CRes :=\n  \[' % re.escape(name)) if name else r'\n  res := \[', s)
    if not m:
        return []
    out, depth, cur = [], 0, ''
    for ch in s[m.end() - 1:]:
        if ch in ')]⟩':
            depth -= 1
            if depth == 0:
                break
        if depth == 1 and ch == ',':
            out.append(' '.join(cur.split()))
            cur = ''
            continue
        if depth >= 1:
            cur += ch
        if ch in '([⟨':
            depth += 1
    if cur.strip():
        out.append(' '.join(cur.split()))
    return out


def cheap_res(k, r):
    """A residual `e(x) < n` that `CoreMode.resFamT` decides by lookups: `x` range checked below `N ≤ n` (`Res.rcBound`)
    or a top-level selector of at most `n` arms (`Res.topSels`)."""
    m = re.fullmatch(r'\.lt \(\.val (\d+)\) \(\.num (\d+)\)', r)
    if not m:
        return False
    import callcres
    x, n = int(m.group(1)), int(m.group(2))
    body = heap.CORE[k][1]
    if not (n < 2 ** 62 and x + 1 < 2 ** 20):
        return False
    N = callcres.rc_bound_top(body, x)
    return (N is not None and N <= n) or any(y == x and a <= n for y, a in callc.top_sels(body))


def parse_res(t):
    """A residual's Lean text (`emitc.lres`) as the mirrors' tuple."""
    toks = re.findall(r'\.\w+|\d+|[()\[\]⟨⟩,]', t)
    pos = [0]

    def peek():
        return toks[pos[0]]

    def take(x=None):
        tok = toks[pos[0]]
        assert x is None or tok == x, (t, tok, x)
        pos[0] += 1
        return tok

    def seq(item, close):
        out = []
        while peek() != close:
            out.append(item())
            if peek() == ',':
                take(',')
        take(close)
        return out

    def num():
        return int(take())

    def cell():
        take('⟨'); take('[')
        bs = seq(lambda: (take('('), num(), take(','), num(), take(')'))[1::2], ']')
        take(',')
        off = num()
        take('⟩')
        return tuple(tuple(b) for b in bs), off

    def idx():
        take('(')
        kind = take()[1:]
        v = cell() if kind == 'mono' else num()
        take(')')
        return kind, v

    def run():
        take('⟨')
        c = cell(); take(',')
        s = num(); take(',')
        lo = idx(); take(',')
        hi = idx()
        take('⟩')
        return c, s, lo, hi

    def cond():
        kind = take()[1:]
        args = []
        while peek().isdigit():
            args.append(num())
        return (kind, *args)

    def res():
        kind = take()[1:]
        if kind == 'under':
            take('[')
            cs = seq(cond, ']')
            take('(')
            r = res()
            take(')')
            return 'under', cs, r
        if kind == 'lt':
            return 'lt', idx(), idx()
        if kind == 'sub':
            return 'sub', cell(), run()
        if kind == 'subP':
            c = cell()
            take('[')
            return 'subP', c, seq(cell, ']')
        return 'subR', run(), run()
    r = res()
    assert pos[0] == len(toks), t
    return r


def res_hint(k, t):
    """The disjunct of `resFamG` the mirrors find to hold of the residual text `t` (`CoreMode.resFamHint`): `1` `resFam`
    over the indexed atoms (`CoreMode.resFamX`), `2` `resQ`, `3` `rcPts`, `4` `rcTab`, `5` the function's own family,
    `6` a ghost family; `0`, `resFamG`'s order, for one `cheapT` takes or none the mirrors see."""
    import callcres
    import fnrules
    if cheap_res(k, t):
        return 0
    r = parse_res(t)
    if all(v < callcres.I.GB for v in callcres.vals(r)):
        if res_q(k, r):
            return 2
        fam = callcres.res_fam(k, r, {'preR': [], 'preP': []})
        # the mirror's `resFam` takes a function's own exponent bounds (`exp_bound`), which are its own family's
        if fam and not any(fnrules.first('exp_bound', k, v) is not None for v in callcres.vals(r)):
            return 1
        if callcres.rc_pts(k, r):
            return 3
        if callcres.rc_tab(k, r):
            return 4
        if fnrules.some('fam', k, r):
            return 5
        if fam:
            return 1
    return 6 if (r[0] == 'sub' and callcres.st_sub(k, r[1]) == r) or fnrules.some('ghost', k, r) else 0


def expq_b(k, x):
    """`CoreMode.expQB`: the mirror's `expq_bound` without a function's own bounds (`exp_bound`, its own family's), None
    where one answers first."""
    import callcres
    import fnrules
    b = callcres.expq0(k, x)
    if b is None and fnrules.first('exp_bound', k, x) is not None:
        return None
    return b if b is not None else callcres.expq_bound(k, x)


def res_q(k, r):
    """`CoreMode.resQ`: an exponent fact's bound (`expQB`) or a dimension fact (`dimLt`), under branch conditions."""
    import callcres
    if r[0] == 'under':
        return res_q(k, r[2])
    if r[0] != 'lt':
        return False
    a, b = r[1], r[2]
    one = lambda i: i[0] == 'mono' and len(i[1][0]) == 1 and i[1][0][0][1] == 1
    if a[0] == 'val' and b[0] == 'num':
        B = expq_b(k, a[1])
        return b[1] < callcres.CAPE and B is not None and B <= b[1]
    if one(a) and b[0] == 'num':
        B = expq_b(k, a[1][0][0][0])
        return b[1] < callcres.CAPE and B is not None and B + a[1][1] <= b[1]
    if a[0] == 'num' and one(b):
        B = expq_b(k, b[1][0][0][0])
        return a[1] < b[1][1] and B is not None and B + b[1][1] < callcres.CAPE
    if a[0] == 'val' and one(b):
        return callcres.dim_ok(k, a[1], 0, b[1][0][0][0], b[1][1])
    if one(a) and one(b):
        return callcres.dim_ok(k, a[1][0][0][0], a[1][1], b[1][0][0][0], b[1][1])
    return False


def hints_text(hs):
    """A list of hints (`0` past its last nonzero one) as a Lean list, or as its runs (`CoreMode.hintRuns`) when that is
    shorter."""
    hs = list(hs)
    while hs and not hs[-1]:
        hs.pop()
    runs = []
    for h in hs:
        if runs and runs[-1][0] == h:
            runs[-1][1] += 1
        else:
            runs.append([h, 1])
    flat = f'[{", ".join(map(str, hs))}]'
    rl = f'(CoreMode.hintRuns [{", ".join(f"({h}, {n})" for h, n in runs)}])'
    return rl if len(rl) < len(flat) else flat


# `Bridge.cellBits`: a cell's lane in a function's cells' lane vector (`CoreMode.laneCell`)
CELL_BITS = 20


def cell_lanes(k):
    """`k`'s values' cells (`B2C.cellJ`, its certificate's `locs`) as a lane vector literal, lanes of `Bridge.cellBits`."""
    import infer
    locs = infer.D['comp'][k]['locs']
    return packed.nat_hex(packed.pack(locs, CELL_BITS))


def sel_bits(body):
    """The selectors of a body's `match`es and `dispatch`es, at any depth, as a bitset literal over value numbers."""
    import heapc
    xs = {t[1] for t in heapc.stmts(body) if t[0] in ('match', 'dispatch')}
    return packed.bits(xs)


def rc_bounds(k, items):
    """The bounds' values of the first range checks of the cheap residuals among `items` (`cheap_res`), whose constants
    `CoreMode.constTS` stores."""
    import callcres
    body = heap.CORE[k][1]
    first = {}
    for a in callcres.top_atoms(body):
        if a[0] == 'rangeCheck' and a[1] not in first:
            first[a[1]] = a
    out = set()
    for r in items:
        m = re.fullmatch(r'\.lt \(\.val (\d+)\) \(\.num \d+\)', r)
        if not m:
            continue
        a = first.get(int(m.group(1)))
        if a is not None and isinstance(a[5], int):
            out.add(a[5])
    return out


def res_cuts(k, items):
    """The slices' ends: each of weight at most `RES_B`, a cheap residual `1 / RES_CHEAP` (`cheap_res`), any other `1`."""
    cuts, acc = [], 0
    for j, r in enumerate(items):
        w = 1 if cheap_res(k, r) else RES_CHEAP
        if acc and acc + w > RES_B * RES_CHEAP:
            cuts.append(j)
            acc = 0
        acc += w
    return cuts + [len(items)]


def res_count(k, po):
    """The number of residuals of `k`'s heap certificate when they are one list literal (`hcert.res := [...]`), else
    0."""
    s = datac_of(k, po)
    i = s.find('\n  res := [')
    if i < 0:
        return 0
    depth, commas, empty = 0, 0, True
    for ch in s[i + len('\n  res := '):]:
        if depth == 1 and ch == ',':
            commas += 1
        if ch in ')]⟩':
            depth -= 1
            if depth == 0:
                break
        elif depth >= 1 and not ch.isspace():
            empty = False
        if ch in '([⟨':
            depth += 1
    return 0 if empty else commas + 1


DK = '(by decide +kernel)'
# `heapOkC`, `heapOkC1` decided on their copies (`HeapLocFast.lean`)
DKH = '(by rw [← CoreMode.heapOkC.kc_eq]; decide +kernel)'
DKH1 = '(by rw [← CoreMode.heapOkC1.kc_eq]; decide +kernel)'
# the route's checks the kernel decides on their copies (`CoreMode/FrameFast.lean`'s `kernel_copy`)
KC_ROOTS = ('codeOkK', 'callsBK', 'callsBLK', 'ownOk', 'retVOk', 'bodyCoreK', 'shapeRestK', 'nzrOkK', 'faRetK',
            'faTailK', 'faCallK', 'loopCodeK', 'frameCoreK')


def dk(stmt):
    """`DK` for a statement, its route checks rewritten to their copies first (`kc_eq`)."""
    rs = [r for r in KC_ROOTS if re.search(r'CoreMode\.%s(?![\w\'])' % r, stmt)]
    return f'(by rw [{", ".join(f"← CoreMode.{r}.kc_eq" for r in rs)}]; decide +kernel)' if rs else DK
# a number equal to, or a bound of, the code's length: its chunks' lengths summed by the recursor (`CoreMode/LenFlat.lean`)
LEN = '(CoreMode.eq_lenFlat (by decide +kernel))'
LEN_LE = '(CoreMode.le_lenFlat (by decide +kernel))'
K = '⟨envC, funC, code.chunks.flatten⟩'


# the heap check with calls and loops as the route takes it (`CoreMode/HeapCSpec.lean`)
HSPEC = 'CoreMode.HeapCSpec cfun.pows cfun.sigOf core hcert'


# a function's lean heap check in its `GenHL` module: its name, its check
HL_RE = re.compile(r'^namespace LeanVM\.Guest\.Fn\.«([^»]+)»$(?:(?!^end ).)*?^theorem heap_okL : HLoc\.(\w+) ',
                   re.M | re.S)


def hl_index():
    """Each function's lean heap check (`heaploc.py`): the module and the check (`okBody`, `okLoop`, `okSplit`,
    `okSel`) of its `Fn.«k».heap_okL`."""
    out = {}
    for f in glob.glob(os.path.join(GUEST, 'CoreMode', 'GenHL', '**', '*.lean'), recursive=True):
        mod = quote('LeanVM.' + os.path.relpath(f, os.path.dirname(GUEST))[:-5].replace(os.sep, '.'))
        for m in HL_RE.finditer(open(f, encoding='utf-8').read()):
            out[m.group(1)] = (mod, m.group(2))
    return out


HL = {}


def heap_spec(k, prf):
    """`HeapCSpec` (`HSPEC`): from the lean items (`HLoc.okBody_spec` and the others, at `Fn.«k».heap_okL`), or for
    `heaploc.HEAPC`'s functions from `prf`, a proof of `heapOkC … = true` (`CoreMode.heapOkC_spec`)."""
    if heaploc.in_heapc(k):
        return f'CoreMode.heapOkC_spec ({prf})'
    assert k in HL, f'{k}: no lean heap check (heaploc.py)'
    return f'CoreMode.HLoc.{HL[k][1]}_spec Fn.«{k}».heap_okL'


def inst(prf):
    """`prf` with the fields of its structure instance, on a line of its own (`\n  { `), a line each: Lean's `.ilean`
    output finds a reference's position by walking its line from the start."""
    i = prf.index('\n  { ') + 3
    d, out, last = 0, [], i
    for p in range(i, len(prf)):
        c = prf[p]
        if c in '([{⟨':
            d += 1
        elif c in ')]}⟩':
            d -= 1
            if d == 0:
                break
        elif c == ',' and d == 1:
            assert prf[p + 1] == ' ', prf
            out.append(prf[last:p + 1])
            last = p + 2
    return prf[:i] + '\n    '.join(out + [prf[last:]])


def thm(k, name, stmt, prf=DK):
    """A theorem of function `k`'s, `Fn.«k».name`: its statement and proof see `k`'s namespace; a proof by a structure
    instance a field a line (`inst`)."""
    if '\n  { ' in prf:
        prf = inst(prf)
    if prf == DK:
        prf = dk(stmt)
    return f'theorem Fn.«{k}».{name} : {stmt} := {prf}\n'


def conj(i, n, h):
    """The `i`th of `n` conjuncts (`∧`, to the right) of `h`'s statement."""
    return h + '.2' * i + ('.1' if i < n - 1 else '')


def merged(k, parts, name='core_all'):
    """Function `k`'s Boolean checks `parts` (`(name, statement)`, or `(name, statement, checked, proof)`: `checked` the
    conjunct evaluated, `proof` the statement's from it, `%s` its proof) in one kernel evaluation (`name`), each read
    back from it, parts with the same conjunct from one: the kernel shares nothing between declarations, so each would
    read the function's data again (its callees' and its own names, each a string the kernel encodes). The text and
    each part's proof by name (`inline`): read back where it is used, not stated as a declaration of its own. A `big`
    function's each conjunct its own theorem, the pack's windows checking them side by side."""
    parts = [p if len(p) == 4 else (p[0], p[1], p[1], '%s') for p in parts]
    cks = list(dict.fromkeys(c for _, _, c, _ in parts))
    if k in BIG:
        first = {}
        out = ''
        for nm, st, c, w in parts:
            if c in first:
                out += thm(k, nm, f'{st} = true', w % first[c])
            elif c == st or sum(1 for p in parts if p[2] == c) == 1:
                out += thm(k, nm, f'{st} = true', w % dk(c))
                first[c] = nm if c == st else None
            else:
                out += thm(k, nm + 'K', f'{c} = true') + thm(k, nm, f'{st} = true', w % (nm + 'K'))
                first[c] = nm + 'K'
        return out, {}
    return (thm(k, name, ' ∧ '.join(f'({c}) = true' for c in cks)),
            {nm: w % conj(cks.index(c), len(cks), name) for nm, st, c, w in parts})


def inline(prf, refs):
    """`prf` with each name of `refs` replaced by its proof, the first ones first."""
    for nm, t in refs.items():
        prf = re.sub(r'(?<![\w.»])%s\b' % re.escape(nm), lambda _: f'({t})', prf)
    return prf


# the code's passes in one walk of its chunks (`CoreMode/CodeK.lean`), each pass read back by `codeOkK_spec`
CODE_K = 'CoreMode.codeOkK cfun envC {} code.chunks'
CODE_SPEC = '(CoreMode.codeOkK_spec %s)'


def code_checks(k):
    """`CoreOk.shape`'s, `calls`' and `jtd`'s passes over the code in one walk of its chunks (`CoreMode.codeOkK`): parts
    of `merged`, or a `big` or long function's in kernel evaluations of their own (the code's `core_code`, the body's
    `core_body`); `shapeOk` from the body's, the code's and the rest's (`shapeOk_of`). The text, the parts and
    `core_shape`'s proof by name (`inline`)."""
    ck = CODE_K.format('true')
    # the body's shape and the rest by the recursors (`bodyCoreK`, `shapeRestK`)
    parts = [('core_body', 'CoreMode.bodyCore cfun.fn.body', 'CoreMode.bodyCoreK cfun.fn.body', 'CoreMode.bodyCore_of_K %s'),
             ('core_rest', 'CoreMode.shapeRest cfun', 'CoreMode.shapeRestK cfun', 'CoreMode.shapeRest_of_K %s'),
             ('core_tgt', 'CoreMode.tgtOk cfun code.chunks.flatten', ck, CODE_SPEC + '.1'),
             ('core_calls', 'code.chunks.flatten.all (CoreMode.jumpCallOk cfun)', ck, CODE_SPEC + '.2.1 rfl'),
             ('core_jtd', 'CoreMode.jtdOk cfun envC code.chunks.flatten', ck, CODE_SPEC + '.2.2')]
    shape = 'CoreMode.shapeOk_of core_body core_tgt core_rest'
    if k not in BIG and not long_body(k):
        return '', parts, {'core_shape': shape}
    out = (thm(k, 'core_body', 'CoreMode.bodyCore cfun.fn.body = true', f"CoreMode.bodyCore_of_K {dk('CoreMode.bodyCoreK')}") +
           thm(k, 'core_rest', 'CoreMode.shapeRest cfun = true', f"CoreMode.shapeRest_of_K {dk('CoreMode.shapeRestK')}") +
           thm(k, 'core_code', f'{ck} = true') +
           ''.join(thm(k, nm, f'{st} = true', w % 'core_code') for nm, st, _, w in parts[2:]))
    return out + thm(k, 'core_shape', 'CoreMode.shapeOk cfun code.chunks.flatten = true', shape), [], {}


def common(k):
    """The fields every route's check shares: the advice's hints, the code fetched, its operands, the powers (by key: its
    index in the program only in the glue, `GlueA`, `GlueC`)."""
    return (f'hints := Mode.hintsEq_of_fn (j := Fn.«{k}».idx) (d := Fn.«{k}».advice) Fn.«{k}».advAt {DK} {LEN_LE} rfl, '
            f'fetch := Exec.guest_fetches Fn.«{k}».code_mem, '
            f'small := Mode.smallOps_of (CoreMode.offSmall_of_mem (f := code) Fn.«{k}».code_mem), '
            f'pows := Exec.PowTree.ok_of_okW Fn.«{k}».pows_ok, fpows := Exec.PowTree.ok_of_okW Fn.«{k}».fpows_ok')


_SIGS = {}


def sig_split(k):
    """A long body with calls, no heap contract: its signature check in parts (`CoreMode.ownOk_of`), its promised
    runs one by one; the number of runs, else None."""
    if not long_body(k):
        return None
    if 'S' not in _SIGS:
        _SIGS['S'] = route.sigs()
    G = _SIGS['S'].get(k)
    return None if G is None else len(G['postR'])


def sig_check(k, split):
    """`core_sig`: a part of `merged`, or a long body's parts (`sig_split`, a body with calls) as their own
    declarations; the text and the parts."""
    a = 'funC.sig cfun cfun.fn.params.length (CoreMode.retN cfun.fn.body)'
    n = sig_split(k) if split else None
    if n is None:
        return '', [('core_sig', f'CoreMode.ownOk {a} (Mode.jtRng envC)')]
    out = (thm(k, 'core_hc', 'cfun.hc = false') +
           thm(k, 'core_sigP', f'CoreMode.sigOkPre {a} (Mode.jtRng envC) = true') +
           thm(k, 'core_sigC', f'CoreMode.sigOkPost {a} = true') +
           thm(k, 'core_sigG', 'CoreMode.sigOkGh cfun cfun.fn.params.length = true'))
    for i in range(n):
        out += thm(k, f'core_sigR{i}', f'CoreMode.chunkAll (CoreMode.postRP {a}) funC.sig.postR {i} = true')
    tail = ('fun i hi ↦ absurd hi (Nat.not_lt_zero _)' if n == 0 else
            'fun i hi ↦ by\n    interval_cases i\n    exacts [%s]' % ', '.join(f'core_sigR{i}' for i in range(n)))
    out += (thm(k, 'core_sigR', f'CoreMode.sigOkPostR {a} = true', f'\n  CoreMode.all_of_chunks {n} {DK} {tail}') +
            thm(k, 'core_sig', f'CoreMode.ownOk {a} (Mode.jtRng envC) = true',
                'CoreMode.ownOk_of core_hc core_sigP core_sigC core_sigR core_sigG'))
    return out, []


# the residual divisors' check: none, else one walk of the code up to the last divisor (`CoreMode.nzrOkK`,
# `CoreMode.takeChunks`)
NZR_N = '(CoreMode.keyEnd cfun.frame.nzr id)'
NZR_K = (f'CoreMode.trieNil cfun.frame.nzr || (CoreMode.keysAll cfun.frame.nzr (fun i ↦ Nat.blt i {NZR_N}) && '
         f'CoreMode.nzrOkK cfun funC.res (CoreMode.takeChunks code.chunks {NZR_N}))')

# the frame run cells at the returns (`CoreOk.faret`): one walk of the code (`CoreMode.faRetK`)
FARET = ('core_faret', 'CoreMode.faRetOk cfun code.chunks.flatten', 'CoreMode.faRetK cfun code.chunks',
         'CoreMode.faRetOk_of_K %s')

# the frame run cells at calls (`CoreOk.facall`, `HCert.fac`): one walk of the code (`CoreMode.faCallK`)
FACALL = ('core_facall', 'CoreMode.faCallOk cfun code.chunks.flatten', 'CoreMode.faCallK cfun code.chunks',
          f'CoreMode.faCallOk_of_K {LEN} %s')


# a loop helper's frame run cells guaranteed at return (`CoreMode.LoopOkC.fas`)
LOOP_FAS = '(cfun.H.fas.isEmpty || !cfun.H.sig.postPR.isEmpty && CoreMode.faIn cfun.fn.body cfun.H.fas)'


# set by `checks`: each function's proof of `bodyCore` (`core_body`), qualified
BODY = {}


def checks(k, j, frame, heap, split=False, pre=()):
    """The kernel's checks of function `k` on the core route (`CoreMode.CoreOk`): its Boolean ones and `pre` in one
    declaration (`merged`), a long body's heavy passes each its own, hence its frame interface."""
    sig, sigp = sig_check(k, split)
    code, codep, shape = code_checks(k)
    nzr = 'CoreMode.nzrOk cfun funC.res code.chunks.flatten'
    whole = frame_whole(frame)
    parts = [*pre, *sigp, ('core_retv', '(cfun.hc || CoreMode.retVOk cfun funC.sig)'), *codep]
    if not whole:
        # its residual divisors' absence first, else their one walk over the code (`nzrOk_of_preK`)
        parts += [('core_nzrc', nzr, NZR_K, f'CoreMode.nzrOk_of_preK {NZR_N} %s'), FARET, FACALL]
    m, refs = merged(k, parts)
    if whole:
        m += thm(k, 'core_frame', f'{FRAME_K} = true')
        refs = {**refs, 'core_nzrc': f'{FRAME_S}.2.1', 'core_faret': f'{FRAME_S}.2.2.1',
                'core_facall': f'({FRAME_S}.2.2.2.2 {LEN})'}
    BODY[k] = re.sub(r'\bcore_all\b', f'Fn.«{k}».core_all', refs.get('core_body', f'Fn.«{k}».core_body'))
    return (m + sig + code +
            thm(k, 'fnSpecC', f'Mode.FnSpecC {K} cfun', inline(
                f'Mode.fnSpecC_of\n  {{ heap := {heap}, pair := pair_ok, frame := {frame}, sig := core_sig, retv := core_retv, '
                f'shape := core_shape, calls := core_calls, jtd := core_jtd, fsig := rfl, fsigs := rfl, fmain := {DK}, '
                f'fhalt := {DK}, xhalt := {DK}, fentry := rfl, flen := {LEN}, xentry := {DK}, dhints := rfl, {common(k)}, '
                f'faret := core_faret, nzrc := core_nzrc, facall := core_facall }}', {**shape, **refs})))


def dsp_arg(k):
    """`CFun.dsp`: callc's `dsp` for a body with a dispatch, nested ones included, else none."""
    return 'dsp' if any(s[0] == 'dispatch' for s in callc.I.stmts(heap.CORE[k][1])) else '[]'


def sem_fields(k):
    """`CFun.sm`, `xpost`, `xpre`: the semantic contracts' table and `k`'s exemptions (`sem.py`)."""
    import sem
    params, body = callc.CORE[k]
    return sem.lean(k, len(params), len(next((s[1] for s in body if s[0] == 'ret'), [])))


def cfun_def(k, j, rest):
    return (f'noncomputable def Fn.«{k}».cfun : CoreMode.CFun := ⟨frameFun, alignCtx, hcert, core, Fn.«{k}».advice, '
            f'Fn.«{k}».pows, {rest}, {sem_fields(k)}⟩\n')


def cfun_c(k, j, frame):
    """A body with calls: its core data, its heap check at its callees' heap signatures `csigs` (`heap_spec`), the
    kernel's checks."""
    return (cfun_def(k, j, f'[], csigs, {dsp_arg(k)}, hcFlag, hcCallees, {callc.gl_lean(k)}'),
            heap_arms(k) + thm(k, 'heap_okC', HSPEC, heap_spec(k, heap_proof(k))) +
            checks(k, j, frame, '.c heap_okC rfl core_callsB rfl rfl', True,
                   [('core_callsB', 'CoreMode.callsB cfun', 'CoreMode.callsBK cfun', 'CoreMode.callsB_of_K %s')]))


def _win_mod(sub, k, *arm):
    """The module `CoreMode/<sub>/<k>[/<arm>]/Ok.lean` of a heap check in windows, if there is one."""
    if os.path.exists(os.path.join(GUEST, 'CoreMode', sub, k, *arm, 'Ok.lean')):
        return '.'.join(['LeanVM.Guest.CoreMode', sub, quote(k), *arm, 'Ok'])
    return None


def heap_win(k):
    """The module of `k`'s heap check in windows (`callc.windows`), if it has one."""
    return _win_mod('GenW', k)


def heap_proof(k):
    """`heapOkC`'s proof, of a `heaploc.HEAPC` function: one kernel evaluation, or its windows' (`GenW/<fn>/Ok.lean`);
    a split at a selector (`callc.split_of`), its shared checks and each arm's, one kernel evaluation each
    (`heapOkC_split`)."""
    if heap_win(k):
        return 'heap_okW'
    sp = callc.split_of(k)
    if sp and sp[1] > ARMS_INLINE:
        return f'CoreMode.heapOkC_split {DK} heap_arms0'
    if sp:
        arms = 'rfl'
        for r in reversed(range(sp[1])):
            arms = f'(CoreMode.selArmsOk_cons {arm_proof(k, r)}\n    {arms})'
        return f'CoreMode.heapOkC_split {DK}\n    {arms}'
    return DKH


# the most arms of a split whose checks are one term: each arm's kernel evaluation is elaborated in its declaration,
# and a longer chain runs out of the elaborator's heartbeats
ARMS_INLINE = 8


def arm_proof(k, r):
    """Arm `r`'s check of a split certificate: its windows', or one kernel evaluation."""
    return f'Fn.«{k}».Arm{r}.heap_okW' if heap_win_arm(k, r) else DKH1


def heap_arms(k):
    """The arms' checks of a split of more than `ARMS_INLINE` arms, a theorem an arm: `heap_arms<r>`, the arms from `r`
    on (`selArmsOk` at the certificate's arms past the first `r`), from arm `r`'s check and `heap_arms<r + 1>`."""
    sp = callc.split_of(k)
    if not sp or sp[1] <= ARMS_INLINE:
        return ''
    n = sp[1]
    return ''.join(
        thm(k, f'heap_arms{r}', f'CoreMode.selArmsOk cfun.pows cfun.sigOf core hcert {r} (hcert.arms.drop {r}) = true',
            f'CoreMode.selArmsOk_cons {arm_proof(k, r)} {"rfl" if r == n - 1 else f"heap_arms{r + 1}"}')
        for r in reversed(range(n)))


def heap_win_arm(k, r):
    """The module of arm `r`'s heap check in windows, of a split certificate (`callc.windows`), if it has one."""
    return _win_mod('GenW', k, 'A%d' % r)


def heap_win_arms(k):
    """The modules of a split certificate's arms in windows."""
    sp = callc.split_of(k)
    return [m for m in (heap_win_arm(k, r) for r in range(sp[1] if sp else 0)) if m]


def loop_tail(k, frame):
    return (f'pair := pair_ok, frame := {frame}, sig := loop_sig, shape := loop_shape, sigE := rfl, fsig := rfl, fentry := rfl, '
            f'flen := {LEN}, xentry := {DK}, xlen := {LEN}, dhints := rfl, {common(k)}, hc := rfl, hcs := rfl')


def cfun_lc(k, j, frame):
    """A loop helper with calls: its core data, the kernel's checks (`CoreMode.LoopOkC`: its heap check at its callees'
    heap signatures `csigs`, `heap_spec`, its signature, code and shape)."""
    if k in LONG:
        # its core data apart (`Gen/<pack>/Cfun.lean`), its passes in windows
        return ('', thm(k, 'heap_okC', HSPEC, heap_spec(k, DK)) +
                thm(k, 'loop_sig', 'CoreMode.sigOkLP funC.sig hcert.sig core.params.length (CoreMode.tailPass core.body) '
                    'cfun.gl cfun.xpre = true') +
                thm(k, 'loop_code', 'CoreMode.loopCodeC cfun code.chunks.flatten = true',
                    f"CoreMode.loopCodeC_of_K {dk('CoreMode.loopCodeK')}") + LONG[k][3] + loop_long(k, j, frame))
    # the checks the frame interface reads, by field: a `big` helper's in place (each its own evaluation), else in
    # `merged`'s one
    ck = CODE_K.format('false')
    fields = [('body', 'loop_body', 'CoreMode.loopBB cfun.fn'),
              ('tgt', 'loop_tgt', 'CoreMode.tgtOk cfun code.chunks.flatten', ck, CODE_SPEC + '.1'),
              ('jtd', 'loop_jtd', 'CoreMode.jtdOk cfun envC code.chunks.flatten', ck, CODE_SPEC + '.2.2'),
              ('calls', 'loop_calls', 'CoreMode.callsBL cfun', 'CoreMode.callsBLK cfun', 'CoreMode.callsBL_of_K %s'),
              ('top', 'loop_top', 'cfun.fn.body.all CoreMode.topOk', 'CoreMode.allTopK cfun.fn.body',
               'CoreMode.allTop_of_K %s'),
              ('gtail', 'loop_gtail', 'CoreMode.tailG cfun'),
              # frame run cells guaranteed at return only beside a pointer run, each within its run (`faIn`)
              ('fas', 'loop_fas', LOOP_FAS),
              # its residual divisors' absence first, else their one walk over the code (`nzrOk_of_preK`)
              ('nzrc', 'loop_nzrc', 'CoreMode.nzrOk cfun funC.res code.chunks.flatten', f'({NZR_K})',
               f'CoreMode.nzrOk_of_preK {NZR_N} %s'),
              # the frame run cells guaranteed at its return: one walk (`faRetK`)
              ('fret', 'loop_fret', 'CoreMode.faRetOk cfun code.chunks.flatten', 'CoreMode.faRetK cfun code.chunks',
               'CoreMode.faRetOk_of_K %s'),
              # its frame runs' cells at its tail call, where it has a semantic contract: one walk (`faTailK`)
              ('fat', 'loop_fat', 'CoreMode.faTailOk cfun code.chunks.flatten', 'CoreMode.faTailK cfun code.chunks',
               f'CoreMode.faTailOk_of_K {LEN} %s'),
              # the frame run cells at its calls, its tail call's included: one walk (`faCallK`)
              ('facall', 'loop_facall', 'CoreMode.faCallOk cfun code.chunks.flatten', 'CoreMode.faCallK cfun code.chunks',
               f'CoreMode.faCallOk_of_K {LEN} %s')]
    inplace = k in BIG
    whole = frame_whole(frame)
    if whole:
        fields = [f for f in fields if f[0] not in ('nzrc', 'fret', 'fat', 'facall')]
    parts = [('loop_sig', 'CoreMode.sigOkLP funC.sig hcert.sig core.params.length (CoreMode.tailPass core.body) cfun.gl cfun.xpre'),
             # the code by one walk of its chunks (`CoreMode.loopCodeK`)
             ('loop_code', 'CoreMode.loopCodeC cfun code.chunks.flatten', 'CoreMode.loopCodeK cfun code.chunks',
              'CoreMode.loopCodeC_of_K %s'), ('loop_shape', 'CoreMode.loopShapeOkC cfun')]
    if not inplace:
        parts += [tuple(f[1:]) for f in fields]
    # an in-place check read back through its walk's lemma states what it evaluates (`show`); the code's walk, which
    # two fields read, once (`loop_codeK`)
    fld = {f[0]: ((DK if len(f) == 3 else f[4] % ('loop_codeK' if f[3] == ck else f'(show {f[3]} = true from {dk(f[3])})'))
                  if inplace else f[1]) for f in fields}
    codek = thm(k, 'loop_codeK', f'{ck} = true') if inplace else ''
    m, refs = merged(k, parts, 'loop_all')
    if whole:
        fld['nzrc'], fld['fret'], fld['fat'] = f'{FRAME_S}.2.1', f'{FRAME_S}.2.2.1', f'({FRAME_S}.2.2.2.1 {LEN})'
        fld['facall'] = f'({FRAME_S}.2.2.2.2 {LEN})'
        codek += thm(k, 'core_frame', f'{FRAME_K} = true')
    return (cfun_def(k, j, f'[], csigs, {dsp_arg(k)}, false, [], {callc.gl_lean(k)}'),
            thm(k, 'heap_okC', HSPEC, heap_spec(k, DK)) + m + codek +
            (thm(k, 'fnSpecC', f'Mode.FnSpecC {K} cfun', inline(
                 f'CoreMode.fnSpecC_of_loopC\n  {{ heap := heap_okC, body := {fld["body"]}, tgt := {fld["tgt"]}, '
                 f'jtd := {fld["jtd"]}, calls := {fld["calls"]}, top := {fld["top"]}, '
                 f'ders := rfl, gw := rfl, fas := {fld["fas"]}, fret := {fld["fret"]}, fat := {fld["fat"]}, facall := {fld["facall"]}, code := loop_code, fsigs := rfl, '
                 f'gtail := {fld["gtail"]}, nzrc := {fld["nzrc"]}, {loop_tail(k, frame)} }}', refs))))


# a long loop helper's passes over its body and code in windows (`CoreMode/LoopWin.lean`, `RouteWin.lean`): nested
# statements per body window, instructions per code window
import windows  # noqa: E402
WIN_STMTS, WIN_CODE = windows.CORE_STMTS, windows.CORE_CODE
# a function's own code window size (`windows.py`)
WIN_CODES = windows.own('CORE_WIN')
# set by `main`: the long loop helpers' modules, each function's mode pack, the module of function `j`'s code
LONG, PACK_OF = {}, {}
codes_mod = None


def pre_stmts(ss):
    """`Bridge.stmtsOf`'s order: each statement, then those nested in it."""
    for s in ss:
        yield s
        if s[0] == 'ite':
            yield from pre_stmts(s[2]); yield from pre_stmts(s[3])
        elif s[0] == 'match':
            for a in s[2]:
                yield from pre_stmts(a)


def mlens(ss):
    """`CoreMode.matchLens`."""
    return [(s[1], len(s[2])) for s in pre_stmts(ss) if s[0] == 'match']


def body_cuts(body, end):
    """Cuts at top-level statements before `end`, each window at most `WIN_STMTS` nested statements."""
    cuts, acc = [], 0
    for i in range(end):
        n = nstmts([body[i]])
        if acc and acc + n > WIN_STMTS:
            cuts.append(i)
            acc = 0
        acc += n
    return cuts


def code_cuts(code, win=WIN_CODE):
    """Cuts of the code every `win` instructions, none right after a `DEREF` (a table read's jump is next)."""
    cuts, b = [], win
    while b < len(code):
        while b < len(code) and code[b - 1][0] == '.deref':
            b += 1
        if b < len(code):
            cuts.append(b)
        b += win
    return cuts


def lst(xs):
    return '[' + ', '.join(xs) + ']'


# a chain's last cut, the end it names: an equation of numbers, the kernel's
FIN = '(by show _ = _; decide +kernel)'


def chain(items, final):
    """`⟨a ≤ b, w, ⟨…⟩⟩` over windows `[(b, proof)]`, ending in `final`."""
    out = final
    for prf in reversed(items):
        out = f'⟨by decide, {prf}, {out}⟩'
    return out


def align_ctx(k):
    """`k`'s alignment context as the `bridge` step wrote it: `(module, name)`, the one with its cells packed ahead
    (`alignCtxP`) for a function aligned over code slices, else `alignCtx`, in its own windows' module or its pack's."""
    own = os.path.join(GUEST, 'Bridge', 'AlignCtx', k, 'Ctx.lean')
    if os.path.exists(own):
        packed = 'alignCtxP' in open(own, encoding='utf-8').read()
        return f'LeanVM.Guest.Bridge.AlignCtx.«{k}».Ctx', 'alignCtxP' if packed else 'alignCtx'
    pack = heap.pack_of()[k][0]
    mod = genfiles.pack_module('Bridge.Align', pack)
    if not os.path.exists(os.path.join(GUEST, 'Bridge', 'Align', mod.split('«')[1][:-1] + '.lean')):
        raise SystemExit(f'core: no alignment context for {k}')
    return mod, 'alignCtx'


def long_loop(k, j, hp, frame_mod, gl):
    """A long loop helper's own modules (`Gen/<hp>/`): its core data (`Cfun`), its body's windows (`BW<i>`: the loop's,
    the cells' and the selectors' checks), its code's (`CW<i>`): `({path: text}, Core imports, Route imports)`."""
    import align as AL
    params, body = heap.CORE[k]
    code = AL.functions()[k]['code']
    n = len(body)
    cs = body_cuts(body, n - 2)
    lb = [0] + cs + [n - 2]
    ml_w = [mlens(body[lb[i]:lb[i + 1]]) for i in range(len(lb) - 1)]
    ml = [m for w in ml_w for m in w]
    ccs = code_cuts(code, WIN_CODES.get(k, WIN_CODE)) + [len(code)]
    cb = [0] + ccs
    base = f'LeanVM.Guest.CoreMode.Gen.«{hp}»'
    files = {}
    hdr = lambda m, w: HEADER(mod=f'{base}.{m}', what=w)
    ns = lambda body_: (f'\nset_option Elab.async false\n\nnamespace LeanVM.Guest\n\n'
                        f'@[expose] public section\n\n{body_}\nend\n\nend LeanVM.Guest\n')
    mlt = lst(f'({x}, {y})' for x, y in ml)
    ctx_mod, ctx = align_ctx(k)
    files['Cfun'] = (hdr('Cfun', f'The core data of `{k}`, apart (its passes are checked in windows).') +
                     ''.join(f'public import {m}\n' for m in sorted({
                         'LeanVM.Guest.CoreMode.RouteWin', quote(frame_mod), ctx_mod,
                         genfiles.pack_module('CoreMode.GenDataLC', hp), 'LeanVM.Guest.Pack.«%s».%s' % heap.pack_of()[k], genfiles.pack_module('CoreMode.GlueC', hp),
                         genfiles.pack_module('CoreMode.Pows', hp),
                         'Spec.Data.AdviceHints'})) +
                     ns(f'noncomputable def Fn.«{k}».cfun : CoreMode.CFun := ⟨frameFun, {ctx}, hcert, core, '
                        f'Fn.«{k}».advice, Fn.«{k}».pows, [], csigs, {dsp_arg(k)}, false, [], {gl}, {sem_fields(k)}⟩\n\n'
                        f'/-- Its `match`es\' selectors and lengths. -/\ndef Fn.«{k}».mlL : List (ℕ × ℕ) :=\n  {mlt}\n'))
    imp = f'public import {base}.Cfun\n'
    cimps, rimps = [f'{base}.Cfun'], [f'{base}.Cfun']
    lws = []
    sl = lambda a, b: f'(CoreMode.slice cfun.fn.body {a} {b})'
    sel = lambda a, b: (f'(CoreMode.noRetTop {sl(a, b)} && CoreMode.selGo Fn.«{k}».idx cfun.fn.params cfun.fn.body '
                        f'(CoreMode.seenF [] (cfun.fn.body.take {a})) {sl(a, b)})')
    # the cells the windows read: the alignment context's trie (`CoreMode.valCell_cellJ`), with its tries stated
    # (`pair.py`'s `ALit`) when it has them, not the certificate's list
    from pair import alit_mod, cut_of
    amod = alit_mod(k) if ctx == 'alignCtxP' else None
    if ctx == 'alignCtxP':
        cx = (f'Fn.«{k}».alignL', f'(Fn.«{k}».alignCtxEq.trans Fn.«{k}».alignL_eq)') if amod else \
            (f'Fn.«{k}».alignCtxP', f'Fn.«{k}».alignCtxEq')
        cl = f'(CoreMode.locs_all_of_eq Fn.«{k}».alignCtxEq rfl)'
        cimp = [ctx_mod.rsplit('.', 1)[0] + '.Ok'] + ([amod] if amod else [])
    else:
        cx, cl, cimp = (f'Fn.«{k}».alignCtx', 'rfl'), '(by decide +kernel)', []
    hc = (f'  have hc := CoreMode.valCell_cellJ (C := Fn.«{k}».cert) (X := {cx[0]}) Fn.«{k}».tie.2.2.1\n'
          f'    (congrArg Prod.fst Fn.«{k}».tie.2.2.2.2) Fn.«{k}».fsEq {cx[1]} {cl}\n')
    # each window's selectors, loop checks and cells in one evaluation (`CoreMode.bodyWin_spec`); the cells and the
    # selectors go on past the loop's windows to the body's end, the last window's own checks
    m = len(lb) - 1
    for i in range(m):
        a, b = lb[i], lb[i + 1]
        bw, mlw = f'Fn.«{k}».bw{i}', lst(f'({x}, {y})' for x, y in ml_w[i])
        text = (f'theorem {bw} : ({sel(a, b)} && CoreMode.cellsWinL Fn.«{k}».idx cfun {sl(a, b)} '
                f'{mlw}) = true := by\n{hc}  rw [CoreMode.selGo_cell hc, CoreMode.selGoK_eq_F, CoreMode.cellsWinL_cell hc]\n  decide +kernel\n'
                f'theorem Fn.«{k}».selw{i} : {sel(a, b)} = true := (CoreMode.bodyWin_spec {bw}).1\n'
                f'theorem Fn.«{k}».lw{i} : CoreMode.winL cfun {sl(a, b)} {mlw} = true :=\n'
                f'  (CoreMode.bodyWin_spec {bw}).2.1\n'
                f'theorem Fn.«{k}».rw{i} : CoreMode.cellsB Fn.«{k}».idx {sl(a, b)} = true :=\n'
                f'  (CoreMode.bodyWin_spec {bw}).2.2\n')
        if i == m - 1:
            text += (f'theorem Fn.«{k}».selw{m} : {sel(n - 2, n - 1)} = true := by\n{hc}'
                     f'  rw [CoreMode.selGo_cell hc, CoreMode.selGoK_eq_F]\n  decide +kernel\n'
                     f'theorem Fn.«{k}».rw{m} : CoreMode.cellsB Fn.«{k}».idx {sl(n - 2, n)} = true := by\n{hc}'
                     '  rw [CoreMode.cellsB_cell hc]\n  decide +kernel\n')
        what = (f'Window {i} of `{k}`\'s body: statements {a} to {b - 1}, its selectors, loop checks and cells' +
                ('; its last statements\' selectors and cells.' if i == m - 1 else '.'))
        files[f'BW{i}'] = (hdr(f'BW{i}', what) + imp + 'public import LeanVM.Guest.CoreMode.BodyWin\n' +
                           ''.join(f'public import {x}\n' for x in cimp) + ns(text))
        cimps.append(f'{base}.BW{i}')
        rimps.append(f'{base}.BW{i}')
        lws.append(f'Fn.«{k}».lw{i}')
    rb, sb = lb + [n], lb + [n - 1]
    rws, sws = [f'Fn.«{k}».rw{i}' for i in range(m + 1)], [f'Fn.«{k}».selw{i}' for i in range(m + 1)]
    cws = []
    # several code windows: each over the slice of the chunks it covers, with the alignment context's tries stated
    # (`CLit`: `pair.py`'s `ALit`, the chunks' lengths), by `CoreMode.cw_of_slice` (`CoreMode/LoopWinS.lean`)
    amod = amod if len(cb) > 2 else None
    if amod:
        clens = AL.functions()[k]['clens']
        files['CLit'] = (hdr('CLit', f'`{k}`\'s code windows\' data: its chunks\' lengths and its core data with the '
                             'alignment context\'s tries stated once.') +
                         ''.join(f'public import {m}\n' for m in sorted({
                             amod, f'{base}.Cfun', 'LeanVM.Guest.CoreMode.LoopWinS', 'LeanVM.Guest.KernelLit'})) +
                         ns(f'kernel_lit Fn.«{k}».clens : List ℕ := Fn.«{k}».code.chunks.map List.length\n\n'
                            f'/-- `cfun`, its alignment context\'s tries stated (`alignL`). -/\n'
                            f'noncomputable def Fn.«{k}».cfunL : CoreMode.CFun := {{ Fn.«{k}».cfun with X := Fn.«{k}».alignL }}\n\n'
                            f'theorem Fn.«{k}».cfun_lit : Fn.«{k}».cfun = Fn.«{k}».cfunL := by\n'
                            f'  rw [Fn.«{k}».cfunL, ← Fn.«{k}».alignL_eq]; rfl\n'))
    for i in range(len(cb) - 1):
        a, b = cb[i], cb[i + 1]
        stmt = (f'theorem Fn.«{k}».cw{i} : (CoreMode.tgtGo cfun mlL {a} (CoreMode.slice code.chunks.flatten {a} {b}) && '
                f'CoreMode.jtdGo cfun envC mlL [] (CoreMode.slice code.chunks.flatten {a} {b})) = true :=')
        if amod:
            prf = (f'\n  CoreMode.cw_of_slice (ca := {cut_of(clens, a)}) (cb := {cut_of(clens, b)})\n'
                   f'    (by rw [Fn.«{k}».clens_eq]; decide +kernel) (by rw [Fn.«{k}».cfun_lit]; decide +kernel)\n')
        else:
            prf = ' by\n  decide +kernel\n'
        files[f'CW{i}'] = (hdr(f'CW{i}', f'Window {i} of `{k}`\'s code: offsets {a} to {b - 1}.') +
                           (f'public import {base}.CLit\n' if amod else imp) + ns(stmt + prf))
        cimps.append(f'{base}.CW{i}')
        cws.append(f'Fn.«{k}».cw{i}')
    pairs = lambda m: lst(f'({x}, {y})' for x, y in m)
    lcs = lst(f'({lb[i + 1]}, {pairs(ml_w[i])})' for i in range(len(lb) - 1))
    wins = f'CoreMode.LoopWins {K} cfun mlL {lcs} {lst(str(c) for c in ccs)}'
    thms = (thm(k, 'loop_rest', 'CoreMode.loopShapeRest cfun = true') +
            thm(k, 'loop_tailL', 'CoreMode.tailL cfun = true') +
            thm(k, 'loop_wins', wins,
                f'⟨{DK}, {chain(lws, FIN)}, loop_tailL, {chain(cws, LEN)}, loop_rest⟩'))
    fn = f'Fn.«{k}».cfun.fn'
    hons = (f'theorem hon{j}_long : (CoreMode.bodyCore {fn}.body || CoreMode.loopBC {fn}) = true ∧ '
            f'(Bridge.stmtsOf {fn}.body).all (CoreMode.ptrCellB {j}) = true ∧ '
            f'(Bridge.stmtsOf {fn}.body).all (CoreMode.retCellB {j}) = true ∧ '
            f'(CoreMode.selGo {j} {fn}.params {fn}.body [] {fn}.body || CoreMode.loopBC {fn}) = true :=\n'
            f'  CoreMode.honB_long (j := {j}) (fn := {fn}) (cs := {lst(str(b) for b in rb[1:])}) '
            f'(ss := {lst(str(b) for b in sb[1:])})\n  {chain(rws, FIN)}\n  {chain(sws, FIN)} {DK}\n'
            f'theorem hon{j}_rest : CoreMode.honRest {j} {fn} = true :=\n'
            f'  CoreMode.honRest_of_C (C := Fn.«{k}».cert) Fn.«{k}».tie.2.2.1 {cl} {DK}\n')
    return files, cimps, rimps, thms, hons


def loop_long(k, j, frame):
    """A long loop helper's checks (`CoreMode.LoopOkC`), its passes by its windows (`loop_wins`), each other heavy one
    its own declaration (its own heartbeats); its frame walk's acceptance `frame` unless the walk is in windows, its
    pairing's by its context (`align_ctx`)."""
    code = 'code.chunks.flatten'
    parts = [('gtail', 'CoreMode.tailG cfun = true'),
             ('env', 'CoreMode.envOk cfun.frame = true'), ('arms', 'CoreMode.armsOk cfun.frame = true'),
             ('flen', f'cfun.frame.len = {code}.length'), ('xlen', f'cfun.X.len = {code}.length'),
             ('xentry', 'cfun.X.entry = funC.entry')]
    # a length of the code: of its chunks, summed, not of their concatenation
    out = ''.join(thm(k, 'loop_' + n, st, LEN if n.endswith('len') else DK) for n, st in parts)
    out += thm(k, 'loop_hints', f'∀ i < {code}.length, Mode.hintsAt Data.adviceHints (funC.entry + i) = '
               f'Mode.hintsAt cfun.frame.hints (funC.entry + i)',
               f'Mode.hintsEq_of_fn (K := {K}) (j := Fn.«{k}».idx) (d := Fn.«{k}».advice) Fn.«{k}».advAt {DK} '
               f'{LEN_LE} rfl')
    out += thm(k, 'loop_fetch', f'Exec.Fetches guestProgram funC.entry {code}',
               f'Exec.guest_fetches Fn.«{k}».code_mem')
    out += thm(k, 'loop_small', f'∀ i (hi : i < {code}.length), CoreMode.SmallOps {code}[i]',
               f'Mode.smallOps_of (CoreMode.offSmall_of_mem (f := code) Fn.«{k}».code_mem)')
    out += thm(k, 'loop_fas', f'{LOOP_FAS} = true')
    f = '(CoreMode.loopFields_of_wins loop_wins)'
    if frame_whole(frame):
        out += thm(k, 'core_frame', f'{FRAME_K} = true')
        out += thm(k, 'loop_fret', 'CoreMode.faRetOk cfun code.chunks.flatten = true', f'{FRAME_S}.2.2.1')
        out += thm(k, 'loop_fat', 'CoreMode.faTailOk cfun code.chunks.flatten = true', f'{FRAME_S}.2.2.2.1 {LEN}')
        out += thm(k, 'loop_facall', 'CoreMode.faCallOk cfun code.chunks.flatten = true', f'{FRAME_S}.2.2.2.2 {LEN}')
    else:
        out += thm(k, 'loop_fret', 'CoreMode.faRetOk cfun code.chunks.flatten = true',
                   f"CoreMode.faRetOk_of_K {dk('CoreMode.faRetK')}")
        out += thm(k, 'loop_fat', 'CoreMode.faTailOk cfun code.chunks.flatten = true',
                   f"CoreMode.faTailOk_of_K {LEN} {dk('CoreMode.faTailK')}")
        out += thm(k, 'loop_facall', 'CoreMode.faCallOk cfun code.chunks.flatten = true',
                   f"CoreMode.faCallOk_of_K {LEN} {dk('CoreMode.faCallK')}")
    return out + thm(k, 'fnSpecC', f'Mode.FnSpecC {K} cfun',
                     'CoreMode.fnSpecC_of_loopC\n  { heap := heap_okC, '
                     f'body := {f}.1, calls := {f}.2.1, top := {f}.2.2.1, '
                     f'tgt := {f}.2.2.2.2.1, jtd := {f}.2.2.2.2.2.1, shape := {f}.2.2.2.2.2.2, '
                     'ders := rfl, gw := rfl, fas := loop_fas, fret := loop_fret, fat := loop_fat, facall := loop_facall, code := loop_code, fsigs := rfl, gtail := loop_gtail, nzrc := CoreMode.nzr_of_wins loop_wins, '
                     f'pair := {"pair_okP" if align_ctx(k)[1] == "alignCtxP" else "pair_ok"}, '
                     f'frame := {"⟨loop_env, loop_arms, frameAcc⟩" if frame.startswith("⟨") else frame}, sig := loop_sig, sigE := rfl, fsig := rfl, '
                     'fentry := rfl, flen := loop_flen, xentry := loop_xentry, xlen := loop_xlen, dhints := rfl, '
                     'hints := loop_hints, fetch := loop_fetch, small := loop_small, '
                     f'pows := Exec.PowTree.ok_of_okW Fn.«{k}».pows_ok, fpows := Exec.PowTree.ok_of_okW Fn.«{k}».fpows_ok, '
                     'hc := rfl, hcs := rfl }')


def cfun_m(k, j, frame):
    """A body without calls: its core data and promised cells, the kernel's checks."""
    post = 'CoreMode.postOk cfun.pows cfun.H cfun.post cfun.fn.body'
    # a promised cell: the guarantees' pass checked with the heap check's (`heap.py`'s `post_ok`)
    pre, hp = ([], 'post_ok') if ROUTE[k]['post'] else ([('core_post', post)], 'core_post')
    return (cfun_def(k, j, 'hpost, [], [], false, [], []'),
            checks(k, j, frame, f'.m1 heap_ok {hp} {DK} rfl rfl rfl', pre=pre))


def core_file(ks, parts):
    """A pack's `Core.lean` body: the functions' core data, then their checks."""
    defs = ''.join(d for d, _ in parts)
    irr = ' '.join(f'Fn.«{k}».pairO Fn.«{k}».pairS' for k in ks)
    thms = ''.join(t for _, t in parts)
    defs = f'@[expose] public section\n\n{defs}\nend\n\n' if defs else ''
    return ('\nnamespace LeanVM.Guest\n\n' + defs + 'public section\n\n'
            f'attribute [local irreducible] {irr}\n\n' + thms + '\nend\n\nend LeanVM.Guest\n')


# a pack with at least `SPLIT_N` independent checks (`core_leaf`, `route_leaf`) of `big` functions has its independent
# checks in windows of at most about `WIN_W` (`weight`) each (`Gen/<pack>/CoreW<i>`, `RouteW<i>`), built side by side
# from its core data alone (`Gen/<pack>/Defs`), and only what assembles them in its `Core` and `Route`: one module's
# checks run one after another
SPLIT_N, WIN_W = 12, 160
# set by `main`: the functions whose checks this generator cuts into parts (`big`)
BIG = set()


def big(k, po):
    """A function some of whose checks this generator cuts into parts (a long body, many residual
    lists), each part about a pass over a long body; a long loop helper's passes are in its windows."""
    return k not in LONG and (nstmts(heap.CORE[k][1]) > HON_SPLIT or
                              len(res_chunks(k, po)) > RES_SPLIT)


def weight(d):
    """A check's estimated cost: `20` for one of a `big` function's, each of `core_code`'s passes one (`RES_B` for a
    slice of its residuals), else `1`."""
    if re.search(r'Fn\.«([^»]+)»', d).group(1) not in BIG:
        return 1
    if d.startswith('theorem res') and 'CoreMode.sliceAll' in d:
        return RES_B
    return 20 * passes(d)


def passes(d):
    """The checks a declaration makes: `core_code`'s conjuncts, else one."""
    return d.split(' := ')[0].count(' && ') + 1 if '.core_code : ' in d else 1


def decls_of(text):
    """A text's declarations, each from its line starting `theorem ` to the next."""
    out = []
    for line in text.splitlines(keepends=True):
        if line.startswith('theorem ') or not out:
            out.append(line)
        else:
            out[-1] += line
    return out


def core_leaf(d):
    """A check of `Core` that cites no other: one kernel evaluation."""
    return d.count('\n') == 1 and d.endswith(f':= {DK}\n')


def route_leaf(d):
    """A check of `Route` on one line, but for the arguments after a long literal (`lanes`), that cites none of the
    pack's others (`res<i>_…`, `hon<i>_…`)."""
    return re.sub(r'\n    (?=\()', ' ', d).count('\n') == 1 and not re.search(r'\b(?:res|hon)\d+_\w', d.split(' : ', 1)[1])


def slices(name, part, stmt, p, l, n, b, unfold=None, cuts=None, wrap=None, hints=None):
    """Theorem `name : stmt`, `stmt` being `l.all p = true` (after unfolding `unfold`; `wrap` of it if given, `p` then
    the predicate `wrap` reads) for a list `l` of `n` entries, from its slices of `b` entries, or ending at `cuts`
    (`part<c>`, `CoreMode.sliceAll`), each its own kernel evaluation. With `hints = (q, sound, hs)`, a slice with a
    nonzero hint in `hs` (one an entry) is checked by `q` at its hints (`CoreMode.sliceAll_of_H`)."""
    cuts = [0] + (cuts or (list(range(b, n, b)) + [n]))

    def proof(c):
        hs = hints and hints[2][cuts[c]:cuts[c + 1]]
        if not hs or not any(hs):
            return 'by decide +kernel'
        return f'CoreMode.sliceAll_of_H {hints[1]} (q := {hints[0]}) (hs := {hints_text(hs)}) (by decide +kernel)'
    out = ''.join(f'theorem {part}{c} : CoreMode.sliceAll {p} {l} {cuts[c]} {cuts[c + 1]} = true := {proof(c)}\n'
                  for c in range(len(cuts) - 1))
    prf = 'CoreMode.all_drop_of_le (by decide +kernel)'
    for c in reversed(range(len(cuts) - 1)):
        prf = f'CoreMode.all_drop_of_slice (by decide) {part}{c}\n    ({prf})'
    pre = f'\n  rw [{unfold}]' if unfold else ''
    prf = f'CoreMode.all_of_drop_zero\n    ({prf})'
    if wrap:
        prf = f'{wrap} ({prf})'
    return out + f'theorem {name} : {stmt} = true := by{pre}\n  exact {prf}\n'


def windows_of(ds):
    """The leaves `ds` (texts) in windows: heaviest first, each to the lightest window, each window in their order."""
    w = [weight(d) for d in ds]
    n = -(-sum(w) // WIN_W)
    load, out = [0] * n, [[] for _ in range(n)]
    for i in sorted(range(len(ds)), key=lambda i: (-w[i], i)):
        b = min(range(n), key=lambda b: (load[b], b))
        load[b] += w[i]
        out[b].append(i)
    return [[ds[i] for i in sorted(b)] for b in out if b]


def split_pack(ds, leaf):
    """`ds` as `(windows, the rest)` when at least `SPLIT_N` of its leaves are a `big` function's, else None."""
    ls = [d for d in ds if leaf(d)]
    if sum(passes(d) for d in ls if weight(d) > 1) < SPLIT_N:
        return None
    return windows_of(ls), [d for d in ds if not leaf(d)]


def hctab_file(packs):
    """`Gen/HcTab.lean`: the table of heap contracts (`CoreMode.hcTab`), each function's by its core data."""
    hc = sorted(heap.hc_fns())
    pk = {k: p for p, ks in packs.items() for k in ks}
    imps = ['LeanVM.Guest.CoreMode.Contracts'] + sorted({'LeanVM.Guest.CoreMode.Gen.«%s».Core' % pk[k] for k in hc})
    items = ',\n    '.join('CoreMode.hcEnt LeanVM.Guest.Fn.«%s».cfun' % k for k in hc)
    return (HEADER(mod='LeanVM.Guest.CoreMode.Gen.HcTab',
                          what='The functions whose contract is their own heap signature (`CFun.hc`), by their core data.') +
            ''.join('public import %s\n' % m for m in imps) +
            '\nnamespace LeanVM.Guest.CoreMode\n\n@[expose] public section\n\n'
            '/-- **The heap contracts\' table**: each function on a heap contract, its entry, signature, frame cells and '
            'counts. -/\nnoncomputable def hcTab : List HcEnt :=\n  [%s]\n\nend\n\nend LeanVM.Guest.CoreMode\n' % items)


ROUTE = {}


def main(check=False):
    R = route.route_sub()
    ROUTE.update(R)
    po = heap.pack_of()
    # by the pack of its code, by key (the pack's `coreFns`);
    # a function's heap data and pairing are in its heap pack's `Gen/<pack>/` (`heap.pack_of`)
    packs = {}
    for k in sorted(R):
        packs.setdefault(R[k]['bpack'], []).append(k)
    frames = index(r'^(?:namespace LeanVM\.Guest\.Fn\.|noncomputable def Fn\.|frame_fn% )«([^»]+)»(?:$|\.frameFun\b| )', glob.glob(os.path.join(GUEST, 'CoreMode', 'Pack', '*', 'Frame*.lean')))
    # a long function's frame walk: its windows chained (`FrameL<k>`), not one of its windows (`FrameD<k>W<m>`)
    frames.update(index(r'^namespace LeanVM\.Guest\.Fn\.«([^»]+)»$', glob.glob(os.path.join(GUEST, 'CoreMode', 'Pack', '*', 'FrameL*.lean'))))
    for k in [k for k in R if k not in frames]:
        genfiles.keep_going('core: no frame walk for %s' % k)
        R.pop(k)
        ROUTE.pop(k, None)
    packs = {}
    for k in sorted(R):
        packs.setdefault(R[k]['bpack'], []).append(k)
    codes = index(r'^kernel_rfl code(\d+) :', glob.glob(os.path.join(GUEST, 'Checked', 'Link*.lean')))
    tabs = index(r'^theorem tab(\d+) :', glob.glob(os.path.join(GUEST, 'Bridge', 'ProgAl', 'Tab*.lean')))
    files = {}
    S = route.sigs()
    # the long loop helpers: their core data apart, their passes in windows (`long_loop`)
    global LONG, PACK_OF, codes_mod
    codes_mod = lambda j: codes[str(j)]
    PACK_OF = {k: p for p, ks in packs.items() for k in ks}
    LONG = {}
    HL.update(hl_index())
    for k in sorted(R):
        if R[k].get('kind') == 'lc' and long_body(k) and loop_windows(k):
            fr = frames[k].replace('.FrameL', '.FrameD')
            fl, cimps, rimps_, thms, hons_ = long_loop(k, R[k]['j'], po[k][0], fr, callc.gl_lean(k))
            for nm, text in fl.items():
                files[os.path.join(GEN, po[k][0], nm + '.lean')] = text
            LONG[k] = (cimps, rimps_, hons_, thms)
    BIG.update(k for k in R if big(k, po))
    for p, ks in sorted(packs.items()):
        imps = {'LeanVM.Guest.Mode.InvCert', 'LeanVM.Guest.CoreMode.Small', 'LeanVM.Guest.CoreMode.LenFlat',
                'LeanVM.Guest.SoundBase', 'LeanVM.Guest.Exec', 'LeanVM.Guest.CoreMode.CodeK',
                'LeanVM.Guest.CoreMode.CallsK'}
        # what only the assemblies read: the heap checks' and a long loop helper's windows
        pimps = set()
        body = []
        for k in ks:
            j = R[k]['j']
            imps.add(quote(frames[k])); imps.add(genfiles.pack_module('CoreMode.GlueC', po[k][0]))
            imps.add(quote(pair_mod(po[k][0], k)))
            imps.add(genfiles.pack_module('CoreMode.Pows', po[k][0]))
            if R[k].get('kind') != 'lc':
                imps |= {'LeanVM.Guest.CoreMode.FaRetK', 'LeanVM.Guest.CoreMode.NzrNil'}
            if os.path.exists(genfiles.pack_path(os.path.join(GUEST, 'CoreMode', 'GenOk'), po[k][0])):
                imps.add(genfiles.pack_module('CoreMode.GenOk', po[k][0]))
            if R[k].get('kind') == 'lc':
                imps.add(genfiles.pack_module('CoreMode.GenDataLC', po[k][0]))
                imps |= {'LeanVM.Guest.CoreMode.CoreLoopC', 'LeanVM.Guest.CoreMode.NzrNil'}
                imps.add('LeanVM.Guest.Pack.«%s».%s' % po[k])
                if not heaploc.in_heapc(k):
                    pimps |= {HL[k][0], 'LeanVM.Guest.CoreMode.HeapLocLoop'}
                if k in LONG:
                    imps.add(LONG[k][0][0])
                    pimps |= set(LONG[k][0][1:])
                body.append(cfun_lc(k, j, frame_term(frames[k], k)))
                continue
            if R[k].get('kind') == 'c':
                imps.add(genfiles.pack_module('CoreMode.GenDataC', po[k][0]))
                if sig_split(k) is not None:
                    imps.add('LeanVM.Guest.CoreMode.SigSplit')
                if not heaploc.in_heapc(k):
                    pimps |= {HL[k][0], 'LeanVM.Guest.CoreMode.HeapLocSound'}
                if heap_win(k):
                    pimps.add(heap_win(k))
                pimps |= set(heap_win_arms(k))
                imps.add('LeanVM.Guest.Pack.«%s».%s' % po[k])
                body.append(cfun_c(k, j, frame_term(frames[k], k)))
                continue
            imps.add(genfiles.pack_module('CoreMode.GenOk', p))
            body.append(cfun_m(k, j, frame_term(frames[k], k)))
        base = 'LeanVM.Guest.CoreMode.Gen.«%s»' % p
        mod = f'{base}.Core'
        data = ('import all LeanVM.Guest.Data.Functions\nimport all Spec.Data.AdviceHints\n'
                'import all LeanVM.Guest.CoreMode.Gen.FrameTab\n'
                'meta import LeanVM.Guest.Packed.NatLit\nmeta import LeanVM.KernelRfl\n\nset_option Elab.async false\n')
        pub = lambda ms: ''.join('public import %s\n' % m for m in sorted(ms))
        tac = lambda t: 'import Mathlib.Tactic.IntervalCases\n' if 'interval_cases' in t else ''
        # past `SPLIT_W`, the core data apart (`Defs`) and the independent checks in windows beside each other
        cut = split_pack(decls_of(''.join(t for _, t in body)), core_leaf)
        if cut:
            cwins, rest = cut
            files[os.path.join(GEN, p, 'Defs.lean')] = (
                HEADER(mod=f'{base}.Defs', what='The core data of `%s` and %d more.' % (ks[0], len(ks) - 1)) + pub(imps) +
                data + '\n\nnamespace LeanVM.Guest\n\n@[expose] public section\n\n' +
                ''.join(d for d, _ in body) + '\nend\n\nend LeanVM.Guest\n')
            for w, ds in enumerate(cwins):
                ws = sorted({re.search(r'Fn\.«([^»]+)»', d).group(1) for d in ds})
                files[os.path.join(GEN, p, f'CoreW{w}.lean')] = (
                    HEADER(mod=f'{base}.CoreW{w}', what='Window %d of the core route\'s checks of `%s`\'s pack.' % (w, ks[0])) +
                    pub({f'{base}.Defs'}) + tac(''.join(ds)) + data + core_file(ws, [('', ''.join(ds))]))
            imps = {f'{base}.Defs'} | {f'{base}.CoreW{w}' for w in range(len(cwins))} | imps | pimps
            text = core_file(ks, [('', ''.join(rest))])
        else:
            imps |= pimps
            text = core_file(ks, body)
        files[os.path.join(GEN, p, 'Core.lean')] = (
            HEADER(mod=mod, what='The core route\'s checks of `%s` and %d more.' % (ks[0], len(ks) - 1)) +
            pub(imps) + tac(text) + data + text +
            f'\nnamespace LeanVM.Guest.ModePack.«{p}»\n\n@[expose] public section\n\n'
            f'/-- The core data of the pack\'s functions on the core route. -/\n'
            f'noncomputable def coreFns : List CoreMode.CFun :=\n  [%s]\n\nend\n\nend LeanVM.Guest.ModePack.«{p}»\n'
            % ', '.join('LeanVM.Guest.Fn.«%s».cfun' % k for k in ks))
        rimps = {'LeanVM.Guest.CoreMode.Route', mod}
        glues, rsplit = set(), set()
        oks, hons, decls = [], [], []
        for i, k in enumerate(ks):
            j = R[k]['j']
            # the tables at `j` through the glue's `tie` (`GlueC`): the route names `k` by its key, `j` only as `Fn.«k».idx`
            assert str(j) in codes and str(j) in tabs, k
            glues.add(genfiles.pack_module('CoreMode.GlueC', po[k][0]))
            x = f'Fn.«{k}».idx'
            hb = '(by decide +kernel)'
            rch = res_chunks(k, po)
            rw = []
            if rch:
                fk = f'Fn.«{k}»'
                fam = f'(CoreMode.resFamG {fk}.cfun.fn {fk}.cfun.xc {fk}.cfun.H.sig.gw)'
                for c in rch:
                    items = res_items(k, po, c)
                    hs = [res_hint(k, t) for t in items]
                    S = f'(S := {sum(1 << b for b in rc_bounds(k, items))})'
                    prf = (f'CoreMode.all_of_THK {S} (hs := {hints_text(hs)})' if any(hs)
                           else f'CoreMode.all_of_TK {S}')
                    hons.append(f'theorem res{i}_{c} : {fk}.{c}.all {fam} = true := {prf} (by decide +kernel)\n')
                rsplit.add('LeanVM.Guest.CoreMode.ResTabK')
                hons.append(f'theorem res{i}_ok : CoreMode.resOk {fk}.cfun = true := by\n'
                            f'  rw [CoreMode.resOk, show {fk}.cfun.H.res = List.flatten [{", ".join(fk + "." + c for c in rch)}] from rfl]\n'
                            f'  simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.all_append, '
                            f'{", ".join(f"res{i}_{c}" for c in rch)}, Bool.and_self]\n')
                rw.append(f'res{i}_ok')
                hb = f'(by rw [{", ".join(rw)}]; decide +kernel)'
            elif res_count(k, po) > 0:
                fk = f'Fn.«{k}»'
                items = res_items(k, po)
                assert len(items) == res_count(k, po), k
                # the range checks' trie, and the constants' at the bounds the cheap residuals read only
                tries = (f'(CoreMode.rcTK {fk}.cfun.fn.body) '
                         f'(CoreMode.constTS {sum(1 << b for b in rc_bounds(k, items))} {fk}.cfun.fn.body)')
                args = f'{fk}.cfun.fn {fk}.cfun.xc {fk}.cfun.H.sig.gw'
                fam = f'(CoreMode.resFamT {tries} {args})'
                hints = (f'(CoreMode.resFamTH {tries} {args})', 'CoreMode.resFamTH_sound', [res_hint(k, t) for t in items])
                hons.append(slices(f'res{i}_ok', f'res{i}_s', f'CoreMode.resOk {fk}.cfun', fam, f'{fk}.cfun.H.res',
                                   len(items), RES_B, 'CoreMode.resOk', res_cuts(k, items), 'CoreMode.all_of_TK',
                                   hints))
                rsplit |= {'LeanVM.Guest.CoreMode.ResSplit', 'LeanVM.Guest.CoreMode.ResTabK'}
                rw.append(f'res{i}_ok')
                hb = f'(by rw [{", ".join(rw)}]; decide +kernel)'
            if k in LONG:
                rimps |= set(LONG[k][1])
                hons.append(LONG[k][2])
                hb = (f'(by rw [CoreMode.honB_of hon{j}_long.1 hon{j}_long.2.1 hon{j}_long.2.2.1 hon{j}_long.2.2.2 '
                      f'hon{j}_rest, CoreMode.faOkB_of_noFA (CoreMode.loopFields_of_wins Fn.«{k}».loop_wins).2.2.2.1'
                      f'{"".join(", " + x for x in rw)}]; decide +kernel)')
            elif nstmts(heap.CORE[k][1]) > HON_SPLIT:
                fn = f'Fn.«{k}».cfun.fn'
                parts = [('body', f'(CoreMode.bodyCore {fn}.body || CoreMode.loopBC {fn})', 'its body\'s statements'),
                         ('ptr', f'(Bridge.stmtsOf {fn}.body).all (CoreMode.ptrCellB {x})', 'its pointers\' cells'),
                         ('ret', f'(Bridge.stmtsOf {fn}.body).all (CoreMode.retCellB {x})', 'its returned values\' cells'),
                         ('sel', f'(CoreMode.selGo {x} {fn}.params {fn}.body [] {fn}.body || CoreMode.loopBC {fn})', 'its `match`es\' selectors'),
                         ('rest', f'CoreMode.honRest {x} {fn}', 'the rest of its frame')]
                # the cells read from a lane vector checked against the certificate's (`CoreMode.lanesEq`), at the data
                # the glue states (`CoreMode.FnV.of_tie`): once (`hon<i>_L`), or in each check where the pack's checks are
                # cut into windows built side by side (`route_leaf`)
                if os.path.join(GEN, p, 'Defs.lean') in files:
                    # (the vector a line of its own: the references after it would be found walking past it)
                    lanes = f'(L := {cell_lanes(k)})\n    (CoreMode.FnV.of_tie Fn.«{k}».tie Fn.«{k}».fsEq) (by decide +kernel)'
                else:
                    hons.append(f'noncomputable def hon{i}_cells : ℕ :=\n  {cell_lanes(k)}\n'
                                f'theorem hon{i}_L : Packed.lanesEq Bridge.cellBits Fn.«{k}».cert.locs hon{i}_cells = true := '
                                'by decide +kernel\n')
                    lanes = f'(L := hon{i}_cells)\n    (CoreMode.FnV.of_tie Fn.«{k}».tie Fn.«{k}».fsEq) hon{i}_L'
                # the pointers' and returned values' cells in one walk (`CoreMode.all_cellB_of_PR`)
                hons.append(f'theorem hon{i}_pr : (Bridge.stmtsOf {fn}.body).all (CoreMode.ptrCellB {x}) = true ∧ '
                            f'(Bridge.stmtsOf {fn}.body).all (CoreMode.retCellB {x}) = true :=\n'
                            f'  CoreMode.all_cellB_of_PR {lanes} (by decide +kernel)\n')
                prf = {'ptr': f'hon{i}_pr.1',
                       # its body's statements, checked with its route's (`core_body`) where both are in this module
                       **({'body': f'Bool.or_eq_true_iff.mpr (Or.inl Fn.«{k}».core_body)'}
                          if R[k].get('kind') != 'lc' and os.path.join(GEN, p, 'Defs.lean') not in files else {}),
                       'ret': f'hon{i}_pr.2',
                       # the atoms remembered cut to those using a selector (`CoreMode.keepIn`)
                       'sel': f'by rw [CoreMode.selGo_of_keepL (j := {x}) (ps := {fn}.params) (B := {fn}.body) '
                              f'{sel_bits(heap.CORE[k][1])}\n    {lanes} (by rw [CoreMode.selGoK_eq_F]; decide +kernel), Bool.true_or]',
                       'rest': f'CoreMode.honRest_of_LR {lanes} (by decide +kernel)'}
                for nm, st, doc in parts:
                    hons.append(f'theorem hon{i}_{nm} : {st} = true := {prf.get(nm, "by decide +kernel")}\n')
                rsplit |= {'LeanVM.Guest.CoreMode.ResTab', 'LeanVM.Guest.CoreMode.CellLanes'}
                hb = (f'(by rw [CoreMode.honB_of hon{i}_body hon{i}_ptr hon{i}_ret hon{i}_sel hon{i}_rest{"".join(", " + x for x in rw)}]; '
                      f'decide +kernel)')
            # its links (`CoreMode.glOk`) evaluated with the rest, the registries read by index;
            # a short body's cells read from a lane vector (`CoreMode.honL`), checked with its frame in one pass, at its
            # data the glue states (`CoreMode.FnV.of_tie`), not looked up by its index
            if k not in LONG and nstmts(heap.CORE[k][1]) <= HON_SPLIT:
                # its body's shape from its route's check where that is in this module (`core_body`), its selectors'
                # atoms kept by the selectors (`honLS`)
                hbody = (f'(Bool.or_eq_true_iff.mpr (Or.inl ({BODY[k]})))'
                         if k in BODY and os.path.join(GEN, p, 'Defs.lean') not in files else '(by decide +kernel)')
                gl = (f'CoreMode.honB_of_honLS (j := {x}) (fn := Fn.«{k}».cfun.fn) (L := {cell_lanes(k)}) '
                      f'(S := {sel_bits(heap.CORE[k][1])}) (CoreMode.FnV.of_tie Fn.«{k}».tie Fn.«{k}».fsEq) {hbody} '
                      '(by decide +kernel)')
                rsplit.add('LeanVM.Guest.CoreMode.CellLanes')
                hb = (f'(by rw [{gl}]; decide +kernel)' if hb == '(by decide +kernel)' else
                      hb.replace('(by rw [', f'(by rw [{gl}, ', 1))
                assert gl in hb, hb
            # the registries read by their keys' bits (`CoreMode.glOkK`, `faOkBK`), not searched; a long loop's
            # `faOkB` is rewritten above
            fast = [f'← CoreMode.glOkK_eq Fn.«{k}».cfun'] + (
                [] if k in LONG else [f'← CoreMode.faOkBK_eq (Cf := Fn.«{k}».cfun) rfl'])
            assert hb.endswith(']; decide +kernel)'), hb
            hb = hb[:-len(']; decide +kernel)')] + ''.join(', ' + x for x in fast) + ']; decide +kernel)'
            # each its own declaration, its own heartbeats
            hx = f'Fn.«{k}».alignCtxEq' if k in LONG and align_ctx(k)[1] == 'alignCtxP' else 'rfl'
            decls.append(f'theorem cfOk{i} : CoreMode.CfOk Fn.«{k}».cfun := CoreMode.cfOk_of_tie (by decide) Fn.«{k}».tie '
                         f'rfl rfl {hx} (by kernel_rfl) {hb}\n')
            oks.append(f'cfOk{i}')
        chain = 'List.forall_mem_nil _'
        for q in reversed(oks):
            chain = 'List.forall_mem_cons.2 ⟨%s, %s⟩' % (q, chain)
        ns = f'namespace LeanVM.Guest.ModePack.«{p}»\n\nopen LeanVM.Guest\n\npublic section\n\n'
        checks_ = ''.join(hons) + ''.join(decls)
        # a pack with its core data apart: its independent checks in windows past `SPLIT_W`, beside its `Core`'s
        cut = split_pack(decls_of(checks_), route_leaf) if os.path.join(GEN, p, 'Defs.lean') in files else None
        if cut:
            rwins, rest = cut
            for w, ds in enumerate(rwins):
                files[os.path.join(GEN, p, f'RouteW{w}.lean')] = (
                    HEADER(mod=f'{base}.RouteW{w}', what='Window %d of the core route\'s data of `%s`\'s pack.' % (w, ks[0])) +
                    pub({f'{base}.Defs', 'LeanVM.Guest.CoreMode.Route'} | glues | rsplit) + data + '\n' + ns + ''.join(ds) +
                    f'\nend\n\nend LeanVM.Guest.ModePack.«{p}»\n')
            rimps |= {f'{base}.RouteW{w}' for w in range(len(rwins))}
            checks_ = ''.join(rest)
        files[os.path.join(GEN, p, 'Route.lean')] = (
            HEADER(mod=f'{base}.Route', what='The core route\'s data of `%s` and %d more, the deployed guest\'s.' % (ks[0], len(ks) - 1)) +
            pub(rimps | glues | rsplit) + data + '\n' + ns + checks_ +
            f'\n/-- The pack\'s core data, each the deployed guest\'s. -/\n'
            f'theorem coreFns_ok : ∀ Cf ∈ coreFns, CoreMode.CfOk Cf :=\n  {chain}\n\nend\n\nend LeanVM.Guest.ModePack.«{p}»\n')
    # a pack's route data in its checks' module, after them
    files = genfiles.merge(files, {os.path.join(GEN, p, 'Core.lean'): (
        'LeanVM.Guest.CoreMode.Gen.«%s».Core' % p, None, [os.path.join(GEN, p, n + '.lean') for n in ('Core', 'Route')])
        for p in packs}, HEADER)
    files[os.path.join(GEN, 'HcTab.lean')] = hctab_file(packs)
    have = (glob.glob(os.path.join(GEN, '*', 'Core.lean')) + glob.glob(os.path.join(GEN, '*', 'Route.lean')) +
            [f for pat in ('Cfun', 'CLit', 'BW*', 'LW*', 'CW*', 'RW*', 'SW*', 'Defs', 'FaRet', 'CoreW*', 'RouteW*') for f in glob.glob(os.path.join(GEN, '*', pat + '.lean'))])
    stale = genfiles.sync(files, have, check)
    lines = sum(text.count('\n') for text in files.values())
    print('core route: %d functions, %d packs, %d files, %d lines' % (len(R), len(packs), len(files), lines) +
          ((', stale: %d %s' % (len(stale), stale[:3])) if check else ''))
    genfiles.fail_if_stale(stale, check)


if __name__ == '__main__':
    main('--check' in sys.argv)
