"""A transcription of the verified emitter, `LeanVM/Guest/Emit/Emit.lean` and `Emit/Check.lean`, over the core IR and
compiled code as `scripts/core-mode/coreir.py` reads them: `emit` lowers a core function at its choices as the Lean
`emit` does, `instr_ok` compares one compiled instruction with one emitted. Kept in step with the Lean by hand, case for
case, so that `gen.py` can write the choices and `conform.py` can report a function's first mismatch without the kernel;
the Lean check (`conform.py --lean`) is the authority.

Instructions are tuples: `('xor', a, b, c)`, `('mul', a, b, c)`, `('set', o, imm)`, `('deref', o1, o2, o3, mode)`,
`('slot', x, first, dst)`, `('jump', oc, od, of)`, `('keccak', m0, m1, m2, m3, tail, b8, cap, out, mode)` (`mode` as
`bridge-cert/data.py`'s `kmode` reads it),
`('fail', why)`. Immediates: `('lit', k0, k1)`, `('gp', e)`, `('pc', t)`, `('entry', f)`, `('halt',)`. Plumbing:
`('const', c, k0, k1)`, `('gp', c, e)`, `('selfFp', q, o)`. A site is a dict with the fields of `Emit.Site`."""


def site(pre=(), mid=(), cells=(), tgts=(), form=0, tbl=0, chain=(), sel=()):
    return dict(pre=list(pre), mid=list(mid), cells=list(cells), tgts=list(tgts), form=form, tbl=tbl, chain=list(chain),
                sel=list(sel))


DEFAULT_SITE = site()


class Ctx:
    """`Emit.Ctx`: the entry, whether `main`, the powers of `g` (bits to exponent), the callees' entries by name, the
    halting pc, the jump tables' base, the precondition's bounds `(cell, n)` and the loop callees' names."""

    def __init__(self, entry, main, pows, entries, halt, tbl_base, pre=(), loops=(), sem=(), mem=(), cuts=(),
                 csem=None, post=(), cpre=None, cpost=None, cmem=None):
        self.entry, self.main, self.pows, self.entries = entry, main, pows, entries
        self.halt, self.tbl_base, self.pre, self.loops = halt, tbl_base, list(pre), list(loops)
        # the certificate's tuples, memory bounds and cuts (`J`, `known`, `knownIf`, `sems`), and the callees' tuples
        self.sem, self.mem, self.cuts = list(sem), list(mem), list(cuts)
        self.csem = dict(csem or {})
        # the function's bounds after, `(return cell, n)`, which each `ret` tests (`postOk`)
        self.post = list(post)
        # the callees' bounds before and after, by name (`preOf`, `postOf`)
        self.cpre, self.cpost = dict(cpre or {}), dict(cpost or {})
        # the callees' bounds on memory before, by name (`memOf`)
        self.cmem = dict(cmem or {})

    def cuts_at(self, pc):
        """`Emit.cutsAt`: the cuts a statement at offset `pc` is past."""
        return [c for c in self.cuts if c['J'] <= pc]

    def mems_at(self, pc):
        """`Emit.memsAt`: the memory bounds known at offset `pc`."""
        out = [m for m in self.mem if m[1] < 2 ** 32]
        for c in self.cuts_at(pc):
            out += [m for m in c['known'] if m[1] < 2 ** 32] + list(c['knownIf'])
        return out

    def sems_at(self, pc):
        """`Emit.semsAt`: the tagged tuples known at offset `pc`."""
        out = list(self.sem)
        for c in self.cuts_at(pc):
            out += list(c['sems'])
        return out

    def loop_ok(self, f, form):
        """`Emit.loopOk`: a call of a loop callee stores its own pointer (`form` bit `1`)."""
        return f not in self.loops or form & 1 == 1


class Scope:
    """What dominates: the self frame pointer cell, the instructions filed by the cell they write (`avail`), the
    `DEREF`s of mode `cell` by their frame cell (`loads`, `Scope::load_cells`), and the frame addresses (`fa`: cell to
    `(base, e, written)`, the value `base·g^e`, `Binding::Gaddr` of an `addr()` and `Scope::mat_cells`)."""
    __slots__ = ('fp', 'avail', 'loads', 'fa', 'bnd')

    def __init__(self, fp=0, avail=None, loads=None, fa=None, bnd=None):
        self.fp = fp
        self.avail = {} if avail is None else avail
        self.loads = {} if loads is None else loads
        self.fa = {} if fa is None else fa
        # the bounds known on cells (`Scope.bnd`: a range check's, a copy's)
        self.bnd = {} if bnd is None else bnd

    def copy(self):
        return Scope(self.fp, self.avail.copy(), dict(self.loads), dict(self.fa), dict(self.bnd))


class Filed(tuple):
    """An instruction an atom's site filed, with that site (`site`), for `unread`."""


class Avail(dict):
    """`Scope.avail` that marks each atom's filing it hands out as read (`unread`)."""

    def __init__(self, *a, read=None):
        super().__init__(*a)
        self.read = set() if read is None else read

    def mark(self, v):
        if isinstance(v, Filed):
            self.read.add(id(v.site))
        return v

    def get(self, k, d=None):
        return self.mark(dict.get(self, k, d))

    def __getitem__(self, k):
        return self.mark(dict.__getitem__(self, k))

    def __contains__(self, k):
        if dict.__contains__(self, k):
            self.mark(dict.__getitem__(self, k))
            return True
        return False

    def items(self):
        return [(k, self.mark(v)) for k, v in dict.items(self)]

    def values(self):
        return [self.mark(v) for v in dict.values(self)]

    def copy(self):
        return Avail(self, read=self.read)


class St:
    """`Emit.St`. The output, pc, sites, table obligations and violations are linear; the scope and the written cells
    fork at a branch."""

    def __init__(self, sites, w):
        self.pc, self.out, self.sites, self.sc, self.tbl = 0, [], sites, Scope(), []
        # the chain a `match` chained into the next one leaves for it (`ChainIn`)
        self.chain = None
        # selectors whose bound `selOk` does not cover, under `Emitter.soft`: the function is counted as uncovered
        self.local = 0
        # a tail call was emitted: the next statement must be `ret []` (`St.tail`)
        self.tail = False
        # the frame addresses this block's own `frameAddr`s filed unwritten: each is materialized before the block
        # ends and before a `ret` (`St.fas`)
        self.fas = []
        # the enclosing blocks' pending frame addresses, which a `ret` also needs written (`St.fasOut`)
        self.fas_out = []
        self.may, self.must, self.bad = w, w, 0


# `Emit.bndFuel`
BND_FUEL = 3


def one_plus_pow(k0):
    """`Check.onePlusPow`: `k` with `k0 = 2^k + 1`, `1 <= k <= 63`."""
    for i in range(63):
        if 2 ** (i + 1) + 1 == k0:
            return i + 1
    return None


def bit(w, c):
    return (w >> c) & 1 == 1


def perm3(x, y, z, p, q, r):
    return sorted((x, y, z)) == sorted((p, q, r)) and (
        (x, y, z) in ((p, q, r), (q, p, r), (p, r, q), (r, p, q), (q, r, p), (r, q, p)))


def kmode_count(m):
    """`KeccakMode.cellCount` of a mode as `bridge-cert/data.py`'s `kmode` reads it."""
    if m[0] == 'cells':
        return m[3]
    return 13 if m[2 if m[0] == 'window' else 1] else 2


def cells_mode(iO, oO, n):
    """`cellsMode`: the mode writing `n` cells in the layouts `iO`, `oO`, if `n` is one, two or thirteen."""
    return ('cells', iO, oO, n) if n in (1, 2, 13) else None


def kmode_text(t):
    """A mode from the compiled code's text, `(.cells true false .two)`, `(.window false true (.plain 3))`,
    `(.place false (.padded 1))`."""
    w = t.replace('(', ' ').replace(')', ' ').split()
    if w[0] == '.cells':
        return ('cells', w[1] == 'true', w[2] == 'true', OUTN[w[3]])
    if w[0] == '.window':
        return ('window', w[1] == 'true', w[2] == 'true', int(w[4]), w[3] == '.padded')
    if w[0] == '.place':
        return ('place', w[1] == 'true', int(w[3]), w[2] == '.padded')
    raise ValueError(t)


def keccak_ins(m0, m1, m2, m3, t, b8, cap):
    return [m0, m1, m2, m3, t, t + 1, t + 2, t + 3, b8, cap, cap + 1, cap + 2, cap + 3]


class Emitter:
    """`emit X cf A`, with `next_site(stmt, st)` in place of `pop` so that `gen.py` can decide a site where it is
    read; `run` pops the given list."""

    def __init__(self, X, locs, fs, np):
        self.X, self.locs, self.fs, self.np = X, locs, fs, np

    # cells
    def c(self, v):
        return self.locs[v] if 0 <= v < len(self.locs) else 0

    def cs(self, vs):
        return [self.c(v) for v in vs]

    # output and freshness
    def push(self, i, st):
        st.pc += 1
        st.out.append(i)

    def need(self, b, why, st):
        if not b:
            self.push(('fail', why), st)

    def fresh_w(self, c, st):
        if c == 0:
            return
        if bit(st.may, c):
            st.bad += 1
        else:
            st.may |= 1 << c
            st.must |= 1 << c

    def rd(self, c, st):
        if not bit(st.must, c):
            st.bad += 1

    def w_arith(self, a, b, c, st):
        ms = (bit(st.must, a), bit(st.must, b), bit(st.must, c))
        if ms == (True, True, True):
            return
        if ms == (False, True, True):
            self.fresh_w(a, st)
        elif ms == (True, False, True):
            self.fresh_w(b, st)
        elif ms == (True, True, False):
            self.fresh_w(c, st)
        else:
            st.bad += 1

    def avail_set(self, sc, o, k):
        i = sc.avail.get(o)
        return i is not None and i[0] == 'set' and i[1] == o and i[2] == k

    def avail_xor(self, sc, d, a, b):
        i = sc.avail.get(d)
        return i is not None and i[0] == 'xor' and perm3(i[1], i[2], i[3], a, b, d)

    def avail_mul(self, sc, d, a, b):
        i = sc.avail.get(d)
        return i is not None and i[0] == 'mul' and i[3] == d and (i[1], i[2]) in ((a, b), (b, a))

    def w_set(self, o, k, st):
        if bit(st.must, o):
            return
        if bit(st.may, o):
            if not self.avail_set(st.sc, o, k):
                st.bad += 1
        else:
            st.may |= 1 << o
            st.must |= 1 << o

    def w_deref(self, o3, st):
        if bit(st.must, o3):
            return
        if bit(st.may, o3):
            st.bad += 1
        else:
            st.may |= 1 << o3
            st.must |= 1 << o3

    def eff(self, i, st):
        k = i[0]
        if k in ('xor', 'mul'):
            self.w_arith(i[1], i[2], i[3], st)
        elif k == 'set':
            self.w_set(i[1], i[2], st)
        elif k == 'deref':
            self.rd(i[1], st)
            if i[4] == 'cell':
                self.w_deref(i[3], st)
        elif k == 'slot':
            self.rd(i[1], st)
            self.fresh_w(i[3], st)
        elif k == 'jump':
            self.rd(i[1], st), self.rd(i[2], st), self.rd(i[3], st)
        elif k == 'keccak':
            for c in keccak_ins(*i[1:8]):
                self.rd(c, st)
            for j in range(kmode_count(i[9])):
                self.w_deref(i[8] + j, st)

    def put(self, i, st):
        self.eff(i, st)
        self.push(i, st)
        if i[0] == 'deref' and i[4] == 'cell':
            # a new tuple, not an append: copies share the cells' entries (`Scope.copy`)
            st.sc.loads[i[3]] = st.sc.loads.get(i[3], ()) + ((i[1], i[2]),)

    def avail_load(self, sc, d, p, off):
        return (p, off) in sc.loads.get(d, ())

    def set_avail(self, c, i, st):
        st.sc.avail[c] = i

    def file_if(self, s, c, i, st):
        """`fileIf`: a `const`, `add` or `mul` atom's instruction filed, unless its site's form is `4`."""
        if s['form'] != 4:
            if isinstance(st.sc.avail, Avail):
                i = Filed(i)
                i.site = s
            self.set_avail(c, i, st)

    def set_const(self, c, k0, k1, st):
        i = ('set', c, ('lit', k0, k1))
        self.put(i, st)
        self.set_avail(c, i, st)

    def holds(self, sc, c, k0):
        """A dominating `SET` put the word `k0` (one limb) in cell `c`."""
        i = sc.avail.get(c)
        return c != 0 and i is not None and i[0] == 'set' and (
            i[2] == ('lit', k0, 0) or (k0 == 1 and i[2] == ('gp', 0)))

    def gp_of(self, sc, c):
        """`gpOf`: the `e` of a dominating `SET` of `g^e` in cell `c`."""
        i = sc.avail.get(c)
        if i is None or i[0] != 'set' or i[1] != c:
            return None
        m = i[2]
        if m[0] == 'gp':
            return m[1]
        if m[0] == 'lit' and m[2] == 0:
            return 0 if m[1] == 1 else self.X.pows.get(m[1])
        return None

    def post_ok(self, sc, vs):
        """`postOk`: each bound after on a return cell, its returned cell's filed bound at most it."""
        b = 2 + self.np
        return all(b <= o and o - b < len(vs) and sc.bnd.get(vs[o - b], n + 1) <= n for o, n in self.X.post)

    def holds_gp(self, sc, c, e):
        """A dominating `SET` put `g^e` in cell `c`."""
        i = sc.avail.get(c)
        if i is None or i[0] != 'set':
            return False
        m = i[2]
        return (m[0] == 'gp' and m[1] == e) or (m[0] == 'lit' and m[2] == 0 and gp_ok(self.X, m[1], e))

    def sel_range(self, sc, xc, n, w):
        """`selRange`: a dominating range check of `xc` below `n` on the witness cells `w = [t1, y, t2, k, e]`."""
        if len(w) != 5:
            return False
        t1, y, t2, k, e = w
        i = sc.avail.get(t2)
        return (self.avail_load(sc, t1, xc, 0) and self.avail_load(sc, t2, y, 0) and i is not None and i[0] == 'mul'
                and i[3] == k and (i[1], i[2]) in ((y, xc), (xc, y)) and self.holds_gp(sc, k, e) and e < n
                and e < 2 ** 32)

    def sel_mem(self, sc, pc, xc, n):
        """`selMem`: `xc` loaded from `fp[p]·g^off` (or through a pointer loaded from `fp[p0]·g^c1`) where a known
        memory bound at most `n` holds."""
        ms = self.X.mems_at(pc)
        for p, off in sc.loads.get(xc, []):
            if off >= 2 ** 32:
                continue
            if any(m[0] == p and m[1] == off and m[2] <= n for m in ms):
                return True
            for p0, c1 in sc.loads.get(p, []):
                if c1 < 2 ** 32 and any(m[0] == p0 and m[1] == 2 ** 32 * (off + 1) + c1 and m[2] <= n for m in ms):
                    return True
        return False

    def one_pow_of(self, sc, q):
        """`onePowOf`: `k` of a dominating `SET` of `1 + g^k` in cell `q`."""
        i = sc.avail.get(q)
        if i and i[0] == 'set' and i[1] == q and i[2][0] == 'lit' and i[2][2] == 0:
            return one_plus_pow(i[2][1])
        return None

    def bool_pow_of(self, sc, u):
        """`boolPowOf`: `k` of a dominating `MUL` of a boolean cell by one holding `1 + g^k`, into `u`."""
        i = sc.avail.get(u)
        if i and i[0] == 'mul' and i[3] == u:
            x, y = i[1], i[2]
            if self.avail_mul(sc, x, x, x) and self.one_pow_of(sc, y) is not None:
                return self.one_pow_of(sc, y)
            if self.avail_mul(sc, y, y, y):
                return self.one_pow_of(sc, x)
        return None

    def mem_bnd_of(self, sc, pc, c):
        """`memBndOf`: a known bound on the memory cell `c` was loaded from, at offset `pc`."""
        ms = self.X.mems_at(pc)
        # the latest load first, as `Scope.loads` files them
        for p, o in reversed(sc.loads.get(c, ())):
            if o < 2 ** 32:
                for m in ms:
                    if m[0] == p and m[1] == o:
                        return m[2]
        return None

    def tab_slots(self, sc, w):
        """`tabSlots`: the slots `(i, e)` of the table at `fp[w]` a cell holding `g^e` was stored at."""
        out = []
        for i in self.set_cells(sc):
            e = self.gp_of(sc, i)
            if e is not None and i in sc.loads:
                out += [(q[1], e) for q in reversed(sc.loads[i]) if q[0] == w]
        return out

    def set_cells(self, sc):
        return [c for c, i in sc.avail.items() if i[0] == 'set']

    def tab_at(self, sc, w, x, o):
        """`tabAt`: slots `o .. o + k - 1` of the table at `fp[w]` known, `k` filed on `x`: the bound above them."""
        k = sc.bnd.get(x)
        if k is None:
            return None
        S = self.tab_slots(sc, w)
        m = 0
        for d in range(k):
            e = next((s[1] for s in S if s[0] == o + d), None)
            if e is None:
                return None
            m = max(m, e + 1)
        return m

    def tab_of(self, sc, c):
        """`tabOf`: `c` read from a table of constants at a bounded power."""
        for p, o in reversed(sc.loads.get(c, ())):
            i = sc.avail.get(p)
            if i and i[0] == 'mul':
                if i[3] != p:
                    continue
                r = self.tab_at(sc, i[1], i[2], o)
                if r is None:
                    r = self.tab_at(sc, i[2], i[1], o)
                if r is not None:
                    return r
        return None

    def bnd_of(self, sc, pc, fuel, c):
        """`bndOf`: a bound the scope gives on cell `c` at offset `pc`, `fuel` products deep."""
        if c in sc.bnd:
            return sc.bnd[c]
        e = self.gp_of(sc, c)
        if e is not None:
            return e + 1
        m = self.mem_bnd_of(sc, pc, c)
        if m is not None:
            return m
        m = self.tab_of(sc, c)
        if m is not None:
            return m
        i = sc.avail.get(c)
        if i and i[0] == 'xor':
            if i[3] != c:
                return None
            x, y = i[1], i[2]
            if self.holds(sc, x, 1) and self.bool_pow_of(sc, y) is not None:
                return self.bool_pow_of(sc, y) + 1
            if self.holds(sc, y, 1) and self.bool_pow_of(sc, x) is not None:
                return self.bool_pow_of(sc, x) + 1
            return None
        if i and i[0] == 'mul' and fuel > 0 and i[3] == c:
            a, b = self.bnd_of(sc, pc, fuel - 1, i[1]), self.bnd_of(sc, pc, fuel - 1, i[2])
            if a is not None and b is not None:
                return max(a + b - 1, 0)
        return None

    def sel_ok(self, sc, xc, n, w, st, mem=True):
        """`selOk`: a precondition bound `(xc, m)`, `m <= n`, a dominating range check, a known memory bound, or a
        bound the scope gives (`bndOf`); without `mem`, `selChain`, the test of a `match` a chain enters: no `bndOf`,
        the memory bound known at the last instruction before it. Under `soft` (`conform.py`) a selector the test
        does not cover is counted as uncovered instead of failing."""
        b = self.bnd_of(sc, st.pc, BND_FUEL, xc) if mem else None
        ok = (any(p == xc and m <= n for p, m in self.X.pre) or self.sel_range(sc, xc, n, w) or
              self.sel_mem(sc, st.pc if mem else max(st.pc - 1, 0), xc, n) or (b is not None and b <= n))
        if not ok and self.soft:
            st.local += 1
            return True
        return ok

    soft = False

    def fp_ok(self, sc, c):
        """Cell `c` holds the frame pointer: the self frame pointer cell, or in `main` (`fp = g^0`) a cell holding
        `1`."""
        return c != 0 and (c == sc.fp or (self.X.main and self.holds(sc, c, 1)))

    def plumb1(self, p, st):
        if p[0] == 'const':
            self.set_const(p[1], p[2], p[3], st)
        elif p[0] == 'gp':
            i = ('set', p[1], ('gp', p[2]))
            self.put(i, st)
            self.set_avail(p[1], i, st)
        elif p[0] == 'selfFp':
            q, o = p[1], p[2]
            self.fresh_w(q, st)
            self.put(('deref', q, 0, 0, 'fp'), st)
            self.put(('deref', q, 0, o, 'cell'), st)
            st.sc.fp = o
        elif p[0] == 'fa':
            src, k, d = p[1], p[2], p[3]
            f = st.sc.fa.get(d)
            ok = f is not None
            if ok:
                base, e, _ = f
                g = st.sc.fa.get(src)
                ok = (src == base and self.holds_gp(st.sc, k, e)) or (
                    g is not None and g[0] == base and g[2] and g[1] < e and self.holds_gp(st.sc, k, e - g[1]))
            self.need(ok, 19, st)
            i = ('mul', src, k, d)
            self.put(i, st)
            self.set_avail(d, i, st)
            if f is not None:
                st.sc.fa[d] = (f[0], f[1], True)

    def plumbs(self, ps, st):
        for p in ps:
            self.plumb1(p, st)

    def next_site(self, stmt, st):
        return st.sites.pop() if st.sites else DEFAULT_SITE

    # atoms
    def emit_keccak(self, ins, outs, mo, st):
        """`emitKeccak`, `mo` the mode at the number of written cells, or `None`."""
        if len(ins) == 13 and outs:
            m0, m1, m2, m3, t, b8, cap = ins[0], ins[1], ins[2], ins[3], ins[4], ins[8], ins[9]
            o = outs[0]
            if ins == keccak_ins(m0, m1, m2, m3, t, b8, cap) and outs == [o + j for j in range(len(outs))]:
                mode = mo(len(outs))
                if mode is not None:
                    self.put(('keccak', m0, m1, m2, m3, t, b8, cap, o, mode), st)
                else:
                    self.push(('fail', 21), st)
                return
        self.push(('fail', 20), st)

    def dest_w(self, d, st):
        if d[0] == 'stack':
            for c in self.cs(d[1]):
                self.fresh_w(c, st)

    def hint_w(self, h, st):
        k = h[0]
        if k in ('witness',):
            self.dest_w(h[2], st)
        elif k == 'bits':
            self.dest_w(h[4], st)
        elif k == 'bitsExp':
            self.dest_w(h[3], st)
        elif k == 'digitsExp':
            self.dest_w(h[-1], st)
        elif k == 'windowsExp':
            self.dest_w(h[5], st)
        elif k == 'limbs':
            for c in self.cs(h[2]):
                self.fresh_w(c, st)
        elif k == 'log2Ceil':
            self.fresh_w(self.c(h[4]), st)
        elif k in ('inverse', 'alloc', 'allocDyn'):
            self.fresh_w(self.c(h[2] if k == 'inverse' else h[1]), st)

    def emit_atom(self, s, a, st):
        k, c, sc = a[0], self.c, st.sc
        if k == 'const':
            d, (k0, k1) = c(a[1]), a[2]
            if s['form'] == 1:
                self.need(self.avail_set(sc, d, ('lit', k0, k1)), 10, st)
            else:
                i = ('set', d, ('lit', k0, k1))
                self.put(i, st)
                self.file_if(s, d, i, st)
        elif k in ('add', 'mul'):
            d, x, y = c(a[1]), c(a[2]), c(a[3])
            op = 'xor' if k == 'add' else 'mul'
            if s['form'] == 1:
                ok = self.avail_xor(sc, d, x, y) if k == 'add' else self.avail_mul(sc, d, x, y)
                self.need(ok, 11 if k == 'add' else 12, st)
            else:
                # filed only where it writes `d` (a division back-solves an operand, `LOp::Solve`, never interned),
                # or checks `d`'s booleanity (`idemNew`)
                i = (op, x, y, d)
                filed = not bit(st.must, d) or (op == 'mul' and x == y == d and d not in st.sc.avail)
                self.put(i, st)
                if filed:
                    self.file_if(s, d, i, st)
        elif k == 'copy':
            d, s_ = c(a[1]), c(a[2])
            if d != s_:
                one = (s['cells'] or [0])[0]
                self.need(self.holds(sc, one, 1), 13, st)
                self.put(('mul', s_, one, d), st)
                # `copyBnd`: the copy's bound
                if s_ in st.sc.bnd:
                    st.sc.bnd[d] = st.sc.bnd[s_]
        elif k == 'load':
            d, p, off = c(a[1]), c(a[2]), a[3]
            if s['form'] == 1:
                self.need(self.avail_load(sc, d, p, off), 18, st)
            elif s['form'] == 2:
                f = sc.fa.get(p)
                if f is None:
                    self.push(('fail', 17), st)
                else:
                    self.put(('deref', f[0], f[1] + off, d, 'cell'), st)
            else:
                self.put(('deref', p, off, d, 'cell'), st)
        elif k == 'assertEq':
            x, y = c(a[1]), c(a[2])
            one = (s['cells'] or [0])[0]
            self.need(self.holds(sc, one, 1), 14, st)
            self.put(('mul', x, one, y), st)
        elif k == 'assertNe':
            x, i, p = c(a[1]), c(a[2]), c(a[3])
            if s['form'] == 1:
                self.put(('set', p, ('lit', 1, 0)), st)
                self.put(('mul', x, i, p), st)
            else:
                # the `SET` checks the product the `MUL` wrote: the assertion, no write
                self.put(('mul', x, i, p), st)
                self.push(('set', p, ('lit', 1, 0)), st)
            self.set_avail(p, ('set', p, ('lit', 1, 0)), st)
        elif k == 'rangeCheck':
            x, y, t1, t2, kk = [c(v) for v in a[1:6]]
            self.put(('deref', x, 0, t1, 'cell'), st)
            self.put(('mul', y, x, kk), st)
            self.put(('deref', y, 0, t2, 'cell'), st)
            # filed under `t2` for a selector's bound (`selRange`)
            self.set_avail(t2, ('mul', y, x, kk), st)
            # `fileRange`: the bound filed on `x`
            K = self.gp_of(st.sc, kk)
            if K is not None and K < 2 ** 32:
                st.sc.bnd[x] = K + 1
        elif k == 'assertInK':
            zero = (s['cells'] or [0])[0]
            self.need(self.holds(sc, zero, 0), 15, st)
            self.put(('jump', zero, c(a[1]), c(a[2])), st)
        elif k == 'keccak':
            self.emit_keccak(self.cs(a[1]), self.cs(a[2]), lambda n: cells_mode(a[3], a[4], n), st)
        elif k == 'keccakMode':
            self.emit_keccak(self.cs(a[1]), self.cs(a[2]), lambda n: a[3] if kmode_count(a[3]) == n else None, st)
        elif k == 'frameAddr':
            run, p = self.cs(a[2]), c(a[1])
            fpc = (s['cells'] or [0])[0]
            if run and self.fp_ok(sc, fpc) and run == list(range(run[0], run[0] + len(run))):
                f = sc.fa.get(p)
                if f is None:
                    sc.fa[p] = (fpc, run[0], False)
                    st.fas.append(p)
                elif f[:2] != (fpc, run[0]):
                    # a frame address already filed elsewhere would never be materialized
                    self.push(('fail', 53), st)
            else:
                self.push(('fail', 16), st)
        elif k == 'hint':
            self.hint_w(a[1], st)
        elif k == 'touch':
            self.put(('deref', c(a[2]), 0, c(a[1]), 'cell'), st)
        else:
            raise ValueError(k)

    # calls
    def derefs_from(self, nfp, o, cells, st):
        for j, x in enumerate(cells):
            self.put(('deref', nfp, o + j, x, 'cell'), st)

    def bnd_kn(self, sc, c, n):
        """`bndKn`: a bound below `n` on cell `c`, filed, the precondition's or a table's (`tabOf`)."""
        if sc.bnd.get(c, n + 1) <= n or any(p == c and m <= n for p, m in self.X.pre):
            return True
        t = self.tab_of(sc, c)
        return t is not None and t <= n

    def pre_call_ok(self, sc, f, args):
        """`preCallOk`: each bound the callee `f` assumes on an argument cell, bounded."""
        return all(2 <= o < 2 + len(args) and self.bnd_kn(sc, args[o - 2], n) for o, n in self.X.cpre.get(f, []))

    def file_post(self, r, cells, f, st):
        """`filePost`: the callee `f`'s bounds after, filed on the cells its returns were loaded into from `r`."""
        for o, n in self.X.cpost.get(f, []):
            if r <= o < r + len(cells):
                st.sc.bnd[cells[o - r]] = n

    def mem_call_ok(self, sc, pc, f, args):
        """`memCallOk`: each bound on memory `(o, c, n)` the callee `f` assumes, read through an argument cell by a
        dominating load, and bounded by a bound on memory known at `pc`."""
        ms = self.X.mems_at(pc)
        for o, c, n in self.X.cmem.get(f, []):
            if not (2 <= o < 2 + len(args) and c < 2 ** 32):
                return False
            a = args[o - 2]
            if not any((a, c) in l for l in sc.loads.values()):
                return False
            if not any(m[0] == a and m[1] == c and m[2] <= n for m in ms):
                return False
        return True

    def sem_call_ok(self, sc, pc, oc, sel, f, args):
        """`Emit.semCallOk`: the callee's bounds (`preCallOk`) and tuples. Under `soft` a callee bound the test does
        not cover is counted (`pre_soft`, the function is uncovered) instead of failing."""
        if not self.pre_call_ok(sc, f, args):
            if not self.soft:
                return False
            self.pre_soft += 1
        return self.mem_call_ok(sc, pc, f, args) and self.sem_tup_ok(sc, pc, oc, sel, f, args)

    pre_soft = 0

    def sem_tup_ok(self, sc, pc, oc, sel, f, args):
        """`Emit.semCallOk`'s tuples: each tagged tuple the callee `f` assumes, on the argument cells, is known at `pc`
        (with its tag, or conditional on a cell a dominating `SET` holds the immediate of), or a pair the condition
        `oc`'s `XOR` makes differ, or at a dispatch's arm `(xc, e)` known with the selector appended."""
        known = self.X.sems_at(pc)
        for t, os_ in self.X.csem.get(f, []):
            if not all(2 <= o < 2 + len(args) for o in os_):
                return False
            cells = [args[o - 2] for o in os_]
            ok = False
            for qt, qc in known:
                if list(qc) != cells:
                    continue
                if qt == t:
                    ok = True
                elif qt >= 2 ** 32:
                    b, pos, imm = qt % 2 ** 32, (qt // 2 ** 32 - 1) % 8, (qt // 2 ** 32 - 1) // 8
                    ok = b == t and t < 2 ** 31 and pos < len(cells) and self.holds(sc, cells[pos], imm)
                if ok:
                    break
            if not ok and t == 1 and len(cells) == 2:
                ok = self.avail_xor(sc, oc, cells[0], cells[1])
            if not ok and sel is not None:
                xc, e = sel
                ok = t < 2 ** 26 and e < 32 and any(
                    qt == 2 ** 31 + 32 * t + e and list(qc) == cells + [xc] for qt, qc in known)
            if not ok:
                return False
        return True

    def emit_call(self, form, f, nfp, en, oc, args, rets, st):
        self.need(bool(oc), 51, st)
        self.put(('set', en, ('entry', f)), st)
        self.fresh_w(nfp, st)
        self.derefs_from(nfp, 2, args, st)
        if form & 1:
            self.put(('deref', nfp, 2 + len(args), nfp, 'cell'), st)
        if form & 2:
            self.put(('deref', nfp, 1, 1, 'cell'), st)
            self.put(('deref', nfp, 0, 0, 'cell'), st)
        else:
            self.put(('deref', nfp, 1, 0, 'fp'), st)
            self.put(('deref', nfp, 0, 0, 'pc'), st)
        self.put(('jump', oc, en, nfp), st)
        self.derefs_from(nfp, 2 + len(args), rets, st)

    def emit_tail(self, f, mid, scale, nfp, en, fpc, oc, args, st):
        fs = self.fs
        self.need(self.fp_ok(st.sc, fpc) and bool(oc), 60, st)
        self.put(('set', scale, ('gp', fs)), st)
        self.put(('mul', fpc, scale, nfp), st)
        self.plumbs(mid, st)
        self.put(('set', en, ('entry', f)), st)
        for j, a in enumerate(args):
            if a != fs + 2 + j:
                self.put(('deref', nfp, 2 + j, a, 'cell'), st)
        if nfp != fs + 2 + len(args):
            self.put(('deref', nfp, 2 + len(args), nfp, 'cell'), st)
        self.put(('deref', nfp, 1, 1, 'cell'), st)
        self.put(('deref', nfp, 0, 0, 'cell'), st)
        self.put(('jump', oc, en, nfp), st)

    def emit_dispatch(self, xc, fs_, first, nfp, jn, en, one, tJ, args, rets, st):
        self.need(self.holds(st.sc, one, 1), 70, st)
        self.fresh_w(nfp, st)
        self.derefs_from(nfp, 2, args, st)
        self.put(('deref', nfp, 1, 0, 'fp'), st)
        self.put(('set', jn, ('pc', tJ)), st)
        self.put(('deref', nfp, 0, jn, 'cell'), st)
        self.put(('slot', xc, first, en), st)
        self.put(('jump', one, en, nfp), st)
        self.need(st.pc == tJ, 71, st)
        for j, f in enumerate(fs_):
            st.tbl.append((first + j, ('entry', f)))
        self.derefs_from(nfp, 2 + len(args), rets, st)

    def ret_copies(self, o, cells, one, st):
        for j, x in enumerate(cells):
            if x != o + j:
                self.need(self.holds(st.sc, one, 1), 83, st)
                self.put(('mul', x, one, o + j), st)

    # branches
    def fork(self, sc0, ent, st):
        st.sc, st.may, st.must = sc0.copy(), ent[0], ent[1]

    def join2(self, sc0, other, st):
        st.sc, st.may, st.must = sc0.copy(), other[0] | st.may, other[1] & st.must

    # statements
    def fas_ok(self, st, ps=None):
        return all(st.sc.fa.get(p, (0, 0, False))[2] for p in (st.fas if ps is None else ps))

    def emit_l(self, stmts, st):
        """A block (`emitB`): its own frame addresses, checked written at its end."""
        outer = (st.fas, st.fas_out)
        st.fas, st.fas_out = [], st.fas + st.fas_out
        for j, s in enumerate(stmts):
            self.last = j + 1 == len(stmts)
            self.emit_s(s, st)
        self.need(st.chain is None and not st.tail, 45, st)
        self.need(self.fas_ok(st), 48, st)
        st.fas, st.fas_out = outer

    def emit_s(self, stmt, st):
        s = self.next_site(stmt, st)
        k = stmt[0]
        if st.chain is not None and not (k == 'match' and s['form'] & 2):
            self.push(('fail', 45), st)
        if st.tail:
            if k == 'ret' and not stmt[1]:
                st.tail = False
            else:
                self.push(('fail', 46 if k == 'match' else 45), st)
        self.plumbs(s['pre'], st)
        if k != 'a':
            # the block's frame addresses are written by the time a statement other than an atom has run its plumbing
            self.need(self.fas_ok(st), 54, st)
        if k == 'a':
            self.emit_atom(s, stmt[1], st)
        elif k == 'ite':
            _, cv, z, n = stmt
            if not (len(s['cells']) >= 2 and s['tgts']):
                self.push(('fail', 34), st)
                return
            bd, fp, tB = s['cells'][0], s['cells'][1], s['tgts'][0]
            sc1 = st.sc.copy()
            self.need(self.fp_ok(sc1, fp), 30, st)
            self.put(('set', bd, ('pc', tB)), st)
            self.put(('jump', self.c(cv), bd, fp), st)
            ent = (st.may, st.must)
            self.emit_l(z, st)
            if not n:
                self.need(st.pc == tB, 31, st)
                self.join2(sc1, ent, st)
            elif len(s['cells']) > 3 and len(s['tgts']) > 1:
                ed, one, tJ = s['cells'][2], s['cells'][3], s['tgts'][1]
                self.need(self.holds(sc1, one, 1), 35, st)
                self.put(('set', ed, ('pc', tJ)), st)
                self.put(('jump', one, ed, fp), st)
                self.need(st.pc == tB, 31, st)
                a_end = (st.may, st.must)
                self.fork(sc1, ent, st)
                self.emit_l(n, st)
                self.need(st.pc == tJ, 32, st)
                self.join2(sc1, a_end, st)
            else:
                self.push(('fail', 33), st)
        elif k == 'match':
            _, xv, arms = stmt
            if s['form'] & 2:
                # entered: the previous `match`'s arms jump through this one's table (`ChainIn`)
                ch = st.chain
                if ch is None:
                    self.push(('fail', 43), st)
                    return
                st.chain = None
                # the chain's jumps land in the arms: nothing above them runs
                jn, fp, one, tJ = ch['jn'], ch['fp'], ch['one'], ch['tJ']
                self.need(self.c(xv) == ch['x'] and s['tbl'] == ch['nf'], 43, st)
                # the chain's jumps land in the arms: nothing above them runs
                self.need(not s["pre"], 47, st)
                self.need(self.sel_ok(st.sc, ch['x'], len(arms), s['sel'], st, mem=False), 46, st)
                sc1 = st.sc.copy()
            else:
                if not (len(s['cells']) >= 4 and s['tgts']):
                    self.push(('fail', 42), st)
                    return
                jn, en, fp, one = s['cells'][:4]
                tJ = s['tgts'][0]
                sc1 = st.sc.copy()
                self.need(self.fp_ok(sc1, fp) and self.holds(sc1, one, 1), 40, st)
                self.need(self.sel_ok(sc1, self.c(xv), len(arms), s['sel'], st), 46, st)
                self.put(('set', jn, ('pc', tJ)), st)
                self.put(('slot', self.c(xv), s['tbl'], en), st)
                self.put(('jump', one, en, fp), st)
            chained = s['form'] & 1 and len(s.get('chain', ())) >= 3
            if s['form'] & 1 and not chained:
                self.push(('fail', 44), st)
                return
            ent = (st.may, st.must)
            acc = None
            for j, arm in enumerate(arms):
                self.fork(sc1, ent, st)
                st.tbl.append((s['tbl'] + j, ('pc', st.pc)))
                self.emit_l(arm, st)
                if chained:
                    en2, xn, nf = s['chain'][:3]
                    self.put(('slot', xn, nf, en2), st)
                    self.put(('jump', one, en2, fp), st)
                elif j + 1 < len(arms):
                    self.put(('jump', one, jn, fp), st)
                w = (st.may, st.must)
                acc = w if acc is None else (acc[0] | w[0], acc[1] & w[1])
            if acc is not None:
                st.may, st.must = acc
            st.sc = sc1.copy()
            if chained:
                st.chain = dict(jn=jn, fp=fp, one=one, tJ=tJ, x=s['chain'][1], nf=s['chain'][2])
            else:
                self.need(st.pc == tJ, 41, st)
        elif k == 'call':
            _, f, args, rets = stmt
            if len(s['cells']) < 3:
                self.push(('fail', 50), st)
                return
            nfp, en, one = s['cells'][:3]
            self.need(self.holds(st.sc, one, 1) and self.X.loop_ok(f, s['form']) and
                      self.sem_call_ok(st.sc, st.pc, one, None, f, self.cs(args)), 52, st)
            # only a `callIf` may be a tail call (bit `2`)
            self.emit_call(s['form'] & 1, f, nfp, en, one, self.cs(args), self.cs(rets), st)
            self.file_post(2 + len(args), self.cs(rets), f, st)
        elif k == 'callIf':
            _, cv, f, args = stmt
            # a tail call (bit `2`, or the loop tail) is outside `main` and followed by `ret []`
            if s['form'] & 4 and len(s['cells']) >= 2:
                if s['form'] & 2:
                    self.need(not self.X.main and self.X.loop_ok(f, s['form']) and
                              self.sem_call_ok(st.sc, st.pc, self.c(cv), None, f, self.cs(args)), 62, st)
                else:
                    self.need(self.X.loop_ok(f, s['form']) and
                              self.sem_call_ok(st.sc, st.pc, self.c(cv), None, f, self.cs(args)), 63, st)
                self.emit_call(s['form'], f, s['cells'][0], s['cells'][1], self.c(cv), self.cs(args), [], st)
                if s['form'] & 2:
                    st.tail = True
            elif not s['form'] & 4 and len(s['cells']) >= 4:
                scale, nfp, en, fpc = s['cells'][:4]
                self.need(not self.X.main and self.sem_call_ok(st.sc, st.pc, self.c(cv), None, f, self.cs(args)), 62,
                          st)
                self.emit_tail(f, s['mid'], scale, nfp, en, fpc, self.c(cv), self.cs(args), st)
                st.tail = True
            else:
                self.push(('fail', 61), st)
        elif k == 'dispatch':
            _, xv, fs_, args, rets = stmt
            if not (len(s['cells']) >= 4 and s['tgts']):
                self.push(('fail', 72), st)
                return
            nfp, jn, en, one = s['cells'][:4]
            self.need(self.sel_ok(st.sc, self.c(xv), len(fs_), s['sel'], st) and
                      all(g not in self.X.loops for g in fs_) and
                      all(self.sem_call_ok(st.sc, st.pc, None, (self.c(xv), e), g, self.cs(args))
                          for e, g in enumerate(fs_)), 73, st)
            self.emit_dispatch(self.c(xv), fs_, s['tbl'], nfp, jn, en, one, s['tgts'][0], self.cs(args), self.cs(rets),
                               st)
        elif k == 'ret':
            vs = stmt[1]
            self.need(self.fas_ok(st, st.fas + st.fas_out), 49, st)
            if self.X.main:
                if len(s['cells']) < 2:
                    self.push(('fail', 81), st)
                    return
                d, one = s['cells'][:2]
                self.need(self.holds(st.sc, one, 1), 80, st)
                self.put(('set', d, ('halt',)), st)
                self.put(('jump', one, d, one), st)
            else:
                one = (s['cells'] or [0])[0]
                self.need(self.post_ok(st.sc, self.cs(vs)), 84, st)
                self.ret_copies(2 + self.np, self.cs(vs), one, st)
                self.plumbs(s['mid'], st)
                self.need(self.holds(st.sc, one, 1), 82, st)
                self.put(('jump', one, 0, 1), st)
        else:
            raise ValueError(k)

    def init(self, sites, fp0):
        w = 0 if self.X.main else (1 << (2 + self.np)) - 1
        st = St(list(reversed(sites)), w)
        if fp0:
            st.sc.fp = fp0
            st.may |= 1 << fp0
            st.must |= 1 << fp0
        return st


def run(X, params, body, locs, sites, fs, fp0, soft=False):
    em = Emitter(X, locs, fs, len(params))
    em.soft = soft
    st = em.init(sites, fp0)
    em.emit_l(body, st)
    st.local += em.pre_soft
    return st


def unread(X, params, body, locs, sites, fs, fp0):
    """The sites of `const`, `add` and `mul` atoms whose filed instruction no later read of the scope finds (a get, a
    membership test or a walk over the entries), in a run at `sites`: filing none of them (form `4`, `fileIf`) leaves
    every read as it was, since a read of a cell finds its latest filing."""
    em = Emitter(X, locs, fs, len(params))
    em.soft = True
    st = em.init(sites, fp0)
    st.sc.avail = Avail(st.sc.avail)
    read = st.sc.avail.read
    filed = []
    file_if = em.file_if

    def track(s, c, i, st):
        if s['form'] != 4:
            filed.append(s)
        file_if(s, c, i, st)
    em.file_if = track
    em.emit_l(body, st)
    return [s for s in filed if id(s) not in read]


# Check.lean
def gp_ok(X, k0, e):
    if k0 == 1:
        return e == 0
    return X.pows.get(k0) == e


def imm_ok(X, k0, k1, imm):
    t = imm[0]
    if t == 'lit':
        return (k0, k1) == (imm[1], imm[2])
    if k1 != 0:
        return False
    if t == 'gp':
        return gp_ok(X, k0, imm[1])
    if t == 'pc':
        return gp_ok(X, k0, X.entry + imm[1])
    if t == 'entry':
        e = X.entries.get(imm[1])
        return e is not None and gp_ok(X, k0, e)
    if t == 'halt':
        return gp_ok(X, k0, X.halt)
    return False


MODES = {'.cell': 'cell', '.fp': 'fp', '.pc': 'pc'}
OUTN = {'.one': 1, '.two': 2, '.all': 13}


def instr_ok(X, ins, e):
    """`instrOk`: the compiled instruction `(op, args)` against the emitted `e`."""
    op, a = ins
    k = e[0]
    if op == 'xor' and k == 'xor':
        return perm3(a[0], a[1], a[2], e[1], e[2], e[3])
    if op == 'mul' and k == 'mul':
        return a[2] == e[3] and (a[0], a[1]) in ((e[1], e[2]), (e[2], e[1]))
    if op == 'set' and k == 'set':
        return a[0] == e[1] and imm_ok(X, a[1], a[2], e[2])
    if op == 'deref' and k == 'deref':
        return (a[0], a[1], a[2]) == (e[1], e[2], e[3]) and MODES[a[3]] == e[4]
    if op == 'deref' and k == 'slot':
        return a[0] == e[1] and a[1] == X.tbl_base + e[2] and a[2] == e[3] and a[3] == '.cell'
    if op == 'jump' and k == 'jump':
        return tuple(a) == tuple(e[1:4])
    if op == 'keccak' and k == 'keccak':
        return tuple(a[:8]) == tuple(e[1:9]) and kmode_text(a[8]) == e[9]
    return False


def first_mismatch(X, code, out):
    """The first index where `lockstep` fails, or `None`."""
    for i, (x, y) in enumerate(zip(code, out)):
        if not instr_ok(X, x, y):
            return i
    if len(code) != len(out):
        return min(len(code), len(out))
    return None
