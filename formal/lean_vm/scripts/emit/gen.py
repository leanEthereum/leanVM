"""The verified emitter's allocation choices (`Emit.Choices`), read off the compiled code: `Gen` walks a core function
as `emit.Emitter` does (the transcription of `Emit/Emit.lean`) and decides each statement's site where the walk reads
it, from the code at that offset. The choices are untrusted: `emit.run` replays them and `conform.py` compares, and
the Lean check is the authority.

How a site is read (each statement's own first instruction is fixed by its kind and its values' cells, `own`):
* `pre`, the plumbing the statement materializes first: the `SET`s and self frame pointer pairs (`plumb_at`) before
  its own first instruction; a statement with no instruction of its own takes none, but the last of its block, which
  takes the plumbing left before the block's end;
* `form`: a `const`, `add` or `mul` an identical instruction dominates is `1` (shared, nothing emitted), one whose
  instruction no later statement reads from the scope `4` (filed nowhere, `emit.unread`); `assertNe`
  `1` when its `SET` comes first; a call's bits from its stores; a `callIf` `4` when a conditional call;
* `cells`, `tgts`, `tbl`, `mid`: the plumbing cells, jump targets and table slot its instructions name."""
import ast
import glob
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import emit as E  # noqa: E402

LEAN_VM = os.path.normpath(os.path.join(HERE, '..', '..'))
sys.path.insert(0, os.path.join(LEAN_VM, 'scripts', 'core-mode'))
sys.path.insert(0, os.path.join(LEAN_VM, 'scripts', 'bridge-cert'))
import data as BD  # noqa: E402


def load():
    """The core IR, compiled code and program data (`coreir.load`), with each function's frame size."""
    import coreir
    D = coreir.load()
    t = open(os.path.join(LEAN_VM, 'LeanVM', 'Guest', 'Data', 'FrameSizes.lean')).read()
    sizes = [int(x) for x in re.search(r'def frameSizes : List ℕ := \[([^\]]*)\]', t).group(1).split(',')]
    # each function's precondition bounds (`Cert.pre`), which the selector-bound test reads
    D['pre'] = {}
    # each function's bounds after (`Cert.post`), which each `ret` tests (`postOk`)
    D['post'] = {}
    # each function's tagged tuples, memory bounds and cuts (`Cert.sem`, `mem`, `cuts`), which the emitter's call and
    # selector tests read
    D['certx'] = {}
    for p in glob.glob(os.path.join(LEAN_VM, 'LeanVM', 'Guest', 'Pack', '*', 'Bundle.lean')):
        t = re.sub(r'^(  \w+ := )data% ', r'\1', open(p).read(), flags=re.M)  # `GuestCert.dataList`
        parts = re.split(r'^namespace LeanVM\.Guest\.Fn\.«([^»]+)»$', t, flags=re.M)
        for k, seg in zip(parts[1::2], parts[2::2]):
            m = re.search(r'^  pre := \[(.*)\]$', seg, re.M)
            if m:
                D['pre'][k] = [(int(a), int(b)) for a, b in
                               re.findall(r'\(\(nat_lit (\d+)\), \(nat_lit (\d+)\)\)', m.group(1))]
            m = re.search(r'^  post := \[(.*)\]$', seg, re.M)
            if m:
                D['post'][k] = [(int(a), int(b)) for a, b in
                                re.findall(r'\(\(nat_lit (\d+)\), \(nat_lit (\d+)\)\)', m.group(1))]
            c = re.search(r'noncomputable def cert : Check\.Cert where\n(.*?)\n(?:/--|\Z)', seg, re.S)
            if c:
                D['certx'][k] = cert_lists(c.group(1))
    D['sig'] = sigs()
    order = sorted(D['comp'], key=lambda k: D['comp'][k]['entry'])
    # index 0 is the jump tables' prologue, then the functions by entry
    D['fs'] = {k: sizes[i + 1] for i, k in enumerate(order)}
    return D


def nlit(s):
    """A literal of naturals, lists and tuples."""
    s = re.sub(r'\(nat_lit (\d+)\)', r'\1', s).replace('⟨', '(').replace('⟩', ')')
    return ast.literal_eval(s)


def cert_lists(body):
    """A certificate's `sem`, `mem` and cuts (`J`, `start`, `known`, `knownIf`, `sems`), from its literal."""
    out = dict(sem=[], mem=[], cuts=[])
    for f in ('sem', 'mem'):
        m = re.search(r'^  %s := (.*)$' % f, body, re.M)
        if m:
            out[f] = [tuple(x) if f == 'mem' else (x[0], list(x[1])) for x in nlit(m.group(1))]
    m = re.search(r'^  cuts := (.*?)\n  ends', body, re.S | re.M)
    if m and m.group(1).strip() != '[]':
        for it in _fields(m.group(1).strip()[1:-1]):
            f = _fields(it.strip()[1:-1])
            out['cuts'].append(dict(J=nlit(f[0]), start=nlit(f[2]), known=[tuple(x) for x in nlit(f[5])],
                                    knownIf=[tuple(x) for x in nlit(f[6])],
                                    sems=[(x[0], list(x[1])) for x in nlit(f[7])]))
    return out


def _fields(s):
    """The comma-separated fields of a literal's body, nested brackets kept whole."""
    out, depth, cur = [], 0, ''
    for ch in s:
        depth += ch in '[(⟨'
        depth -= ch in '])⟩'
        if ch == ',' and depth == 0:
            out.append(cur.strip())
            cur = ''
        else:
            cur += ch
    return out + [cur.strip()]


def sigs():
    """Each compiled function's signature (`Fn.«k».sig`, `Pack/*/Sig.lean`) by its compiler's name (`BD.fn_name` of the
    signature's index): `nargs`, and its entry environment, bounds, memory and tagged tuples as their literals, and
    `ns` its namespace."""
    out = {}
    for p in glob.glob(os.path.join(LEAN_VM, 'LeanVM', 'Guest', 'Pack', '*', 'Sig.lean')):
        parts = re.split(r'^namespace LeanVM\.Guest\.Fn\.«([^»]+)»$', open(p).read(), flags=re.M)
        for ns, seg in zip(parts[1::2], parts[2::2]):
            m = re.search(r'def sig : Check\.Sig :=\s*(?:data% )?⟨(.*?)⟩\s*\nend', seg, re.S)
            if m:
                f = _fields(m.group(1))
                nm = BD.fn_name(int(f[0]))
                out[nm] = dict(name=nm, ns=ns, nargs=int(f[2]), env=f[4], pre=f[5], post=f[6], mem=f[7], sem=f[8])
    return out


def callee_ok(s, loops):
    """`Emit.calleeOk`: no entry environment but a loop callee's own pointer at `2 + n`, the callee among `loops` (its
    bounds, bounds on memory and tagged tuples are the context's, `preOf`, `postOf`, `memOf`, `semOf`, which the calls
    test and file)."""
    return s['env'] == '[]' or (s['env'] == '[(%d, (.fpg 0))]' % (2 + s['nargs']) and s['name'] in loops)


def callees(body, out=None):
    """The names a body's calls, conditional calls and dispatches name."""
    out = set() if out is None else out
    for s in body:
        if s[0] == 'call':
            out.add(s[1])
        elif s[0] == 'callIf':
            out.add(s[2])
        elif s[0] == 'dispatch':
            out.update(s[2])
        elif s[0] == 'ite':
            callees(s[2], out), callees(s[3], out)
        elif s[0] == 'match':
            for a in s[2]:
                callees(a, out)
    return out


class Prog:
    """What every function's context shares."""

    def __init__(self, D):
        self.D = D
        comp = D['comp']
        self.entries = {}
        for cname, sname in D['stable'].items():
            if sname in comp:
                self.entries[cname] = comp[sname]['entry']
        for sname, c in comp.items():
            self.entries.setdefault(sname, c['entry'])
        total = max(c['entry'] + c['count'] for c in comp.values())
        b = 1
        while b < total + 1:
            b *= 2
        self.halt = b - 1
        self.tbl_base = min(D['jt'])
        self.pows = D['pows']
        self.entry_exps = set(self.entries.values())
        # each function's results computed once, by `(what, function)`: its choices (`choices`), its conformance
        # (`conform.check`)
        self.memo = {}

    def ctx(self, k):
        c = self.D['comp'][k]
        # the callees whose signature has an entry environment: loop helpers, whose calls store their own pointer
        loops = sorted(f for f in callees(self.D['core'][k][1]) if f in self.D['sig'] and self.D['sig'][f]['env'] != '[]')
        cx = self.D['certx'].get(k, dict(sem=[], mem=[], cuts=[]))
        # the callees' tagged tuples, by the names the calls use
        csem = {f: [(x[0], list(x[1])) for x in nlit(self.D['sig'][f]['sem'])]
                for f in callees(self.D['core'][k][1]) if f in self.D['sig']}
        # the callees' bounds before and after and on memory, by the names the calls use (`preOf`, `postOf`, `memOf`)
        cpre, cpost, cmem = {}, {}, {}
        for f in callees(self.D['core'][k][1]):
            if f in self.D['sig']:
                for d, fld in ((cpre, 'pre'), (cpost, 'post'), (cmem, 'mem')):
                    b = [tuple(x) for x in nlit(self.D['sig'][f][fld])]
                    if b:
                        d[f] = b
        return E.Ctx(c['entry'], k == 'main', self.pows, self.entries, self.halt, self.tbl_base,
                     self.D['pre'].get(k, []), loops, cx['sem'], cx['mem'], cx['cuts'], csem,
                     self.D['post'].get(k, []), cpre, cpost, cmem)


def k_exp(X, k0, k1):
    """The exponent `e` of a `SET` immediate `g^e`, if it is one the program names."""
    if k1 != 0:
        return None
    if k0 == 1:
        return 0
    return X.pows.get(k0)


FOLD_MAX = 1 << 16


class Miss(Exception):
    pass


class Gen(E.Emitter):
    def __init__(self, X, locs, fs, np, code, prog):
        super().__init__(X, locs, fs, np)
        self.code, self.prog, self.sites = code, prog, []
        # the generator follows the code: a selector the bound test does not cover is the replay's to report
        self.soft = True
        self.n = len(code)

    # reading the code
    def at(self, i):
        return self.code[i] if 0 <= i < self.n else (None, [])

    def is_pc_imm(self, k0, k1):
        e = k_exp(self.X, k0, k1)
        return e is not None and (self.X.entry <= e < self.X.entry + self.n or e in self.prog.entry_exps
                                  or e == self.X.halt)

    def plumb_at(self, i, sc):
        """The plumbing at offset `i` and its length, in scope `sc`: a `SET` of a constant, a self frame pointer pair,
        or a frame address's product."""
        op, a = self.at(i)
        if op == 'set' and not self.is_pc_imm(a[1], a[2]):
            return ('const', a[0], a[1], a[2]), 1
        if op == 'mul' and a[2] in sc.fa and not sc.fa[a[2]][2]:
            base = sc.fa[a[2]][0]
            for src, k in ((a[0], a[1]), (a[1], a[0])):
                if src == base or (src in sc.fa and sc.fa[src][2]):
                    return ('fa', src, k, a[2]), 1
        if op == 'deref' and a[1] == 0 and a[2] == 0 and a[3] == '.fp':
            op2, b = self.at(i + 1)
            if op2 == 'deref' and b[0] == a[0] and b[1] == 0 and b[3] == '.cell':
                return ('selfFp', a[0], b[2]), 2
        return None, 0

    def plumb_run(self, i, stop, sc):
        """The plumbing from offset `i` up to the first offset `stop` accepts, from scope `sc` (updated)."""
        out = []
        while not stop(i):
            p, n = self.plumb_at(i, sc)
            if p is None:
                break
            out.append(p)
            self.sc_step(p, sc)
            i += n
        return out, i

    def sc_step(self, p, sc):
        """The scope past one piece of plumbing, without emitting."""
        if p[0] == 'const':
            sc.avail[p[1]] = ('set', p[1], ('lit', p[2], p[3]))
        elif p[0] == 'selfFp':
            sc.fp = p[2]
        elif p[0] == 'fa':
            f = sc.fa[p[3]]
            sc.fa[p[3]] = (f[0], f[1], True)
            sc.avail[p[3]] = ('mul', p[1], p[2], p[3])

    def one_in(self, sc):
        """A cell of the scope holding `1`, for `main`'s frame pointer."""
        for c, i in sc.avail.items():
            if self.holds(sc, c, 1):
                return c
        return 0

    # own first instructions
    def own(self, stmt, st):
        """`(form, test)`: the statement's form where it has a choice, and whether the instruction at an offset is its
        own first one (`None`: it emits nothing). The scope is the one past the plumbing, which `test` cannot see, so
        a test reads only the statement's own cells."""
        c, k = self.c, stmt[0]
        X = self.X
        if k == 'a':
            a = stmt[1]
            t = a[0]
            if t == 'const':
                d, (k0, k1) = c(a[1]), a[2]
                if self.avail_set(st.sc, d, ('lit', k0, k1)):
                    return 1, None
                return 0, lambda i: self.at(i)[0] == 'set' and self.at(i)[1] == [d, k0, k1]
            if t in ('add', 'mul'):
                d, x, y = c(a[1]), c(a[2]), c(a[3])
                if (self.avail_xor if t == 'add' else self.avail_mul)(st.sc, d, x, y):
                    return 1, None
                op = 'xor' if t == 'add' else 'mul'
                return 0, lambda i: self.at(i)[0] == op and d in self.at(i)[1]
            if t == 'copy':
                d, s_ = c(a[1]), c(a[2])
                if d == s_:
                    return 0, None
                byfp = lambda i: self.at(i)[0] == 'deref' and self.at(i)[1][1:3] == [s_, d]
                bymul = lambda i: self.at(i)[0] == 'mul' and self.at(i)[1][2] == d
                # a frame cell read through the frame's own address (`DEREF fpc s d`), or a `MUL` by one: the code says
                j = self.plumb_run(st.pc, lambda i: byfp(i) or bymul(i), st.sc.copy())[1]
                return (2, byfp) if byfp(j) else (0, bymul)
            if t == 'load':
                d, p, off = c(a[1]), c(a[2]), a[3]
                if self.avail_load(st.sc, d, p, off):
                    return 1, None
                f = st.sc.fa.get(p)
                plain = lambda i: self.at(i)[0] == 'deref' and self.at(i)[1][0] == p
                if f is not None and f[1] + off <= FOLD_MAX:
                    folded = lambda i: self.at(i)[0] == 'deref' and self.at(i)[1][:3] == [f[0], f[1] + off, d]
                    # the compiler folds a load through a name bound to the address, not one through a word read
                    # back from memory that shares the address's cell: the code says which
                    j = self.plumb_run(st.pc, lambda i: folded(i) or plain(i), st.sc.copy())[1]
                    if folded(j) or not plain(j):
                        return 2, folded
                return 0, plain
            if t == 'touch':
                p = c(a[2])
                return 0, lambda i: self.at(i)[0] == 'deref' and self.at(i)[1][0] == p
            if t == 'assertEq':
                x, y = c(a[1]), c(a[2])
                return 0, lambda i: self.at(i)[0] == 'mul' and self.at(i)[1][2] == y
            if t == 'assertNe':
                p = c(a[3])
                return None, lambda i: (self.at(i)[0] == 'mul' and self.at(i)[1][2] == p) or (
                    self.at(i)[0] == 'set' and self.at(i)[1] == [p, 1, 0] and self.at(i + 1)[0] == 'mul')
            if t == 'rangeCheck':
                x = c(a[1])
                return 0, lambda i: self.at(i)[0] == 'deref' and self.at(i)[1][0] == x
            if t == 'assertInK':
                return 0, lambda i: self.at(i)[0] == 'jump'
            if t == 'keccak':
                return 0, lambda i: self.at(i)[0] == 'keccak'
            if t == 'frameAddr':
                return 0, 'frameAddr'
            if t == 'hint':
                return 0, None
            raise Miss('atom ' + t)
        if k == 'ite':
            cv = c(stmt[1])
            return 0, lambda i: (self.at(i)[0] == 'set' and self.at(i + 1)[0] == 'jump'
                                 and self.at(i + 1)[1][0] == cv and self.at(i + 1)[1][1] == self.at(i)[1][0])
        if k == 'match':
            xv = c(stmt[1])
            return 0, lambda i: (self.at(i)[0] == 'set' and self.at(i + 1)[0] == 'deref'
                                 and self.at(i + 1)[1][0] == xv)
        if k in ('call', 'callIf'):
            f = stmt[1] if k == 'call' else stmt[2]
            e = X.entries.get(f)

            def call_first(i):
                op, a = self.at(i)
                return op == 'set' and k_exp(X, a[1], a[2]) == e
            if k == 'call':
                return 0, call_first
            return None, lambda i: call_first(i) or (
                self.at(i)[0] == 'set' and k_exp(X, self.at(i)[1][1], self.at(i)[1][2]) == self.fs
                and self.at(i + 1)[0] == 'mul')
        if k == 'dispatch':
            args = self.cs(stmt[3])

            def disp_first(i):
                op, a = self.at(i)
                if op != 'deref' or a[3] not in ('.cell', '.fp'):
                    return False
                return (a[1], a[2]) == ((2, args[0]) if args else (1, 0))
            return 0, disp_first
        if k == 'ret':
            if X.main:
                return 0, lambda i: self.at(i)[0] == 'set' and k_exp(X, *self.at(i)[1][1:3]) == X.halt
            o = 2 + self.np
            vs = self.cs(stmt[1])
            firsts = [(x, o + j) for j, x in enumerate(vs) if x != o + j]

            def ret_first(i):
                op, a = self.at(i)
                if firsts:
                    return op == 'mul' and a[2] == firsts[0][1]
                return op == 'jump' and a[1:] == [0, 1]
            return 0, ret_first
        raise Miss('stmt ' + k)

    def next_site(self, stmt, st):
        i = st.pc
        if stmt[0] == 'match' and st.chain is not None:
            s = E.site(form=2, tbl=st.chain['nf'], sel=self.sel_of(st.sc, st.chain['x'], len(stmt[2])))
            self.chain_of(s, stmt, s['tbl'])
            self.sites.append(s)
            return s
        form, test = self.own(stmt, st)
        sc = st.sc.copy()
        if test == 'frameAddr':
            # `addr()` sets the self frame pointer where it is (`stack_addr`), its product where it is first read
            pre = []
            p, n = self.plumb_at(i, sc)
            if p is not None and p[0] == 'selfFp' and not sc.fp:
                pre = [p]
                self.sc_step(p, sc)
            s = E.site(pre=pre, cells=[sc.fp if not self.X.main else self.one_in(sc)])
            self.sites.append(s)
            return s
        if test is None:
            pre = self.plumb_run(i, lambda _: False, sc)[0] if self.last else []
            s = E.site(pre=pre, form=form or 0)
            self.sites.append(s)
            return s
        pre, j = self.plumb_run(i, test, sc)
        s = E.site(pre=pre, form=form or 0)
        try:
            self.fill(s, stmt, j, sc, st)
        except (IndexError, TypeError) as ex:  # the code is not this statement's: the replay reports where
            if os.environ.get("GEN_DEBUG"):
                print("fill", stmt[0], repr(ex), file=sys.stderr)
        self.sites.append(s)
        return s

    def sel_of(self, sc, xc, n):
        """The witness cells `[t1, y, t2, k, e]` of a dominating range check of the selector `xc` below `n`
        (`selRange`), `[]` when the precondition bounds it or none does."""
        if any(p == xc and m <= n for p, m in self.X.pre):
            return []
        for t2, i in sc.avail.items():
            if i[0] != 'mul' or i[3] == t2 or xc not in (i[1], i[2]):
                continue
            y, k = (i[2] if i[1] == xc else i[1]), i[3]
            m = sc.avail.get(k)
            e = None
            if m is not None and m[0] == 'set':
                e = m[2][1] if m[2][0] == 'gp' else k_exp(self.X, m[2][1], m[2][2])
            t1 = next((c for c, l in sc.loads.items() if (xc, 0) in l), None)
            w = [t1, y, t2, k, e]
            if e is not None and t1 is not None and self.sel_range(sc, xc, n, w):
                return w
        return []

    def chain_of(self, s, stmt, tbl):
        """Whether the `match`'s arms end in the next one's table jump (`ChainNext`): read before arm `1`, whose
        offset the program's jump table holds."""
        if len(stmt[2]) < 2:
            return
        a1 = self.prog.D['jt'].get(self.X.tbl_base + tbl + 1)
        if a1 is None:
            return
        a1 -= self.X.entry
        op, a = self.at(a1 - 2)
        op2, b = self.at(a1 - 1)
        if op == 'deref' and op2 == 'jump' and b[1] == a[2] and a[1] >= self.X.tbl_base:
            s['form'] |= 1
            s['chain'] = [a[2], a[0], a[1] - self.X.tbl_base]

    def imm_t(self, i):
        """The function offset a `SET`'s immediate names."""
        a = self.at(i)[1]
        e = k_exp(self.X, a[1], a[2])
        return None if e is None else e - self.X.entry

    def fill(self, s, stmt, j, sc, st):
        """The site's fields read from the statement's own instructions, from offset `j`."""
        k = stmt[0]
        at = self.at
        def other(a, x):
            return a[1] if a[0] == x else a[0]
        if k == 'a':
            t = stmt[1][0]
            if t == 'assertNe' and at(j)[0] == 'set':
                s['form'] = 1
            elif t == 'copy':
                s['cells'] = [at(j)[1][0]] if at(j)[0] == 'deref' else [other(at(j)[1], self.c(stmt[1][2]))]
            elif t == 'assertEq':
                s['cells'] = [other(at(j)[1], self.c(stmt[1][1]))]
            elif t == 'assertInK':
                s['cells'] = [at(j)[1][0]]
            return
        if k == 'ite':
            tB = self.imm_t(j)
            s['cells'] = [at(j)[1][0], at(j + 1)[1][2]]
            s['tgts'] = [tB]
            if stmt[3]:
                s['cells'] += [at(tB - 2)[1][0], at(tB - 1)[1][0]]
                s['tgts'].append(self.imm_t(tB - 2))
            return
        if k == 'match':
            s['sel'] = self.sel_of(sc, self.c(stmt[1]), len(stmt[2]))
            s['cells'] = [at(j)[1][0], at(j + 1)[1][2], at(j + 2)[1][2], at(j + 2)[1][0]]
            s['tgts'] = [self.imm_t(j)]
            s['tbl'] = at(j + 1)[1][1] - self.X.tbl_base
            self.chain_of(s, stmt, s['tbl'])
            return
        if k == 'call' or (k == 'callIf' and k_exp(self.X, *at(j)[1][1:3]) != self.fs):
            nargs = len(stmt[2] if k == 'call' else stmt[3])
            en = at(j)[1][0]
            nfp = at(j + 1)[1][0]
            s['cells'] = [nfp, en]
            form = 4 if k == 'callIf' else 0
            p = j + 1 + nargs
            if at(p)[0] == 'deref' and at(p)[1][:3] == [nfp, 2 + nargs, nfp]:
                form |= 1
                p += 1
            if at(p)[0] == 'deref' and at(p)[1] == [nfp, 1, 1, '.cell']:
                form |= 2
            s['form'] = form
            if k == 'call':
                s['cells'].append(at(p + 2)[1][0])
            return
        if k == 'callIf':
            scale = at(j)[1][0]
            nfp = at(j + 1)[1][2]
            sc2 = sc.copy()
            sc2.avail[scale] = ('set', scale, ('gp', self.fs))
            mid, q = self.plumb_run(j + 2, lambda i: self.at(i)[0] == 'set' and
                                    k_exp(self.X, *self.at(i)[1][1:3]) == self.X.entries.get(stmt[2]), sc2)
            s['cells'] = [scale, nfp, at(q)[1][0], other(at(j + 1)[1], scale)]
            s['mid'] = mid
            return
        if k == 'dispatch':
            s['sel'] = self.sel_of(sc, self.c(stmt[1]), len(stmt[2]))
            nargs = len(stmt[3])
            nfp = at(j)[1][0]
            js = j + nargs + 1
            s['cells'] = [nfp, at(js)[1][0], at(js + 2)[1][2], at(js + 3)[1][0]]
            s['tgts'] = [self.imm_t(js)]
            s['tbl'] = at(js + 2)[1][1] - self.X.tbl_base
            return
        if k == 'ret':
            if self.X.main:
                s['cells'] = [at(j)[1][0], at(j + 1)[1][0]]
                return
            o = 2 + self.np
            ncopies = sum(1 for jj, x in enumerate(self.cs(stmt[1])) if x != o + jj)
            s['mid'], q = self.plumb_run(j + ncopies, lambda i: False, sc.copy())
            s['cells'] = [at(q)[1][0]]
            return


def loop_fp(X, code, fs, np):
    """A loop helper's own frame pointer cell, `2 + np`, which its caller writes (`lower_func`'s `loop_frame`): the
    cell its tail call multiplies by `g^fs`."""
    for i in range(len(code) - 1):
        op, a = code[i]
        if op == 'set' and k_exp(X, a[1], a[2]) == fs and code[i + 1][0] == 'mul' and code[i + 1][1][1] == a[0] \
                and code[i + 1][1][0] == 2 + np:
            return 2 + np
    return 0


def choices(prog, k):
    """The choices of function `k` (`Emit.Choices`): its sites and its loop frame pointer cell, read once (`Prog.memo`);
    no caller changes them."""
    if ('choices', k) in prog.memo:
        return prog.memo['choices', k]
    D = prog.D
    params, body = D['core'][k]
    c = D['comp'][k]
    X = prog.ctx(k)
    g = Gen(X, c['locs'], D['fs'][k], len(params), c['code'], prog)
    g.last = False
    fp0 = loop_fp(X, c['code'], D['fs'][k], len(params))
    st = g.init([], fp0)
    g.emit_l(body, st)
    # a `const`, `add` or `mul` whose filed instruction no statement reads files none (form `4`)
    for s in E.unread(X, params, body, c['locs'], g.sites, D['fs'][k], fp0):
        s['form'] = 4
    prog.memo['choices', k] = g.sites, fp0
    return g.sites, fp0
