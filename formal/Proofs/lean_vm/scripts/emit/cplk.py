"""Which functions pass `Emit.emitOkK2C` beyond `emitOkK2` (`Emit/CplK.lean`): a Python mirror of completeness's
checks, run on the Python emitter's states. `kc_ok(prog, k)` is true only when every check the kernel decides holds:
the body returning only at its end (`lastOkC`), a loop helper's own frame pointer a fixed cell, and the companion's
verdict (`finalC`): each statement's checks at its site, each separately counted arm (`Data.cplArms`) within its
counts, and every path's other counts within `pmax`. The plumbing data (`B2C.Plumb`) and the self cells are read off
the packs' `Bundle.lean`.

Usage: python3 -I scripts/emit/cplk.py [--only F ...]  (prints the functions that fail and why)"""
import ast
import glob
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import emit as E  # noqa: E402
import gen as G  # noqa: E402

LEAN_VM = os.path.normpath(os.path.join(HERE, '..', '..'))


def _lit(s):
    s = re.sub(r'\(nat_lit (\d+)\)', r'\1', s)
    s = s.replace('⟨', '(').replace('⟩', ')')
    # a constant `(.k k0 k1 k2)` as `('k', k0, k1 + 2^64·k2)` (`compiled.set_imm`)
    k = lambda m: "('k', %s, %d)" % (m.group(1), int(m.group(2)) | int(m.group(3)) << 64)
    s = re.sub(r'\(\.k (\d+) (\d+) (\d+)\)', k, s)
    s = re.sub(r'\(\.fpg (\d+)\)', r"('fpg', \1)", s)
    s = re.sub(r'\.k (\d+) (\d+) (\d+)', k, s)
    s = re.sub(r'\.fpg (\d+)', r"('fpg', \1)", s)
    return ast.literal_eval(s)


def _fields(block):
    out, cur = {}, None
    for line in block.split('\n'):
        m = re.match(r'  (\w+) := (.*)', line)
        if m:
            cur = m.group(1)
            out[cur] = m.group(2)
        elif cur and line.startswith('    '):
            out[cur] += ' ' + line.strip()
    return out


def plumbs():
    """Each compiled function's `B2C.Plumb` (`stat`, `sites`, `arms`, `pmax`) and self cells, by its namespace."""
    res = {}
    for f in glob.glob(os.path.join(LEAN_VM, 'LeanVM/Guest/Pack/*/Bundle.lean')):
        t = re.sub(r'^(  \w+ := )data% ', r'\1', open(f).read(), flags=re.M)  # `GuestCert.dataList`
        parts = re.split(r'^namespace LeanVM\.Guest\.Fn\.«([^»]*)»\n', t, flags=re.M)
        for i in range(1, len(parts), 2):
            name, body = parts[i], parts[i + 1]
            m = re.search(r'noncomputable def plumb : B2C\.Plumb where\n(.*?)\n\n', body, re.S)
            if not m:
                continue
            P = {k: _lit(v) for k, v in _fields(m.group(1)).items()}
            for k in ('stat', 'sites', 'arms', 'pmax'):
                P.setdefault(k, [])
            em = re.search(r'facts := \{ env := (\[[^\]]*\])', body)
            P['env'] = [e[0] for e in _lit(em.group(1))] if em else []
            res[name] = P
    return res


OPS = {'xor': 0, 'mul': 1, 'set': 2, 'deref': 3, 'slot': 3, 'jump': 4, 'keccak': 5}


def _cnt(out, a, b):
    v = [0] * 6
    for i in out[a:b]:
        j = OPS.get(i[0])
        if j is not None:
            v[j] += 1
    return v


def _add(u, w):
    return [x + y for x, y in zip(u, w)]


def _max(u, w):
    return [max(x, y) for x, y in zip(u, w)]


def _hint_uses(h):
    d = lambda x: list(x[1]) if x[0] == 'stack' else [x[1]]
    k = h[0]
    if k == 'witness':
        return d(h[2])
    if k in ('bits', 'bitsExp', 'windowsExp'):
        return [h[1]] + d(h[-1])
    if k == 'digitsExp':
        return [h[1]] + ([h[6]] if h[6] is not None else []) + d(h[7])
    if k == 'limbs':
        return [h[1]] + list(h[2])
    if k == 'log2Ceil':
        return [h[4]] + d(h[1])
    if k == 'inverse':
        return [h[1], h[2]]
    if k == 'alloc':
        return [h[1]]
    if k == 'allocDyn':
        return [h[1], h[2]]
    raise ValueError(k)


def _atom_uses(a):
    k = a[0]
    if k == 'const':
        return [a[1]]
    if k in ('add', 'mul', 'assertNe'):
        return [a[1], a[2], a[3]]
    if k in ('copy', 'assertEq', 'assertInK', 'load'):
        return [a[1], a[2]]
    if k == 'rangeCheck':
        return [a[1], a[2], a[5]]
    if k == 'keccak':
        return list(a[1]) + list(a[2])
    if k == 'frameAddr':
        return [a[1]] + list(a[2])
    if k == 'hint':
        return _hint_uses(a[1])
    if k == 'touch':
        return [a[2]]
    raise ValueError(k)


class Chk(E.Emitter):
    """The emitter, its statements checked as `CplK.hooks` does."""

    def setup(self, prog, k, P, body, acs=None):
        D = prog.D
        self.why = []
        # the `match`es counted separately: each arm's counts, by selector
        self.acs = acs or {}
        self.P = P
        self.stat = {}
        for c, w in P['stat']:
            self.stat[c] = w  # `setF` in order: the last entry of a cell wins
        inv = {}
        for cn, sn in D['stable'].items():
            inv.setdefault(sn, []).append(cn)
        self.names = {k} | set(inv.get(k, []))
        self.stable = D['stable']
        self.plumbsP = prog._plumbs
        ta = []
        self.loop = False
        if len(body) >= 2 and body[-1] == ('ret', []) and body[-2][0] == 'callIf':
            if body[-2][2] in self.names:
                self.loop = True
                ta = body[-2][3]
        self.nx = [self.fs + 2 + j for j, v in enumerate(ta) if self.c(v) == self.fs + 2 + j]
        self.spans = {}
        self.info = {}
        # past a `match` chained into the next one: one more than the chain's target cells left (`CS.pend`)
        self.pend = 0
        # the chained `match`es' next selectors, named at the `match` (`chainCk`'s `selN`)
        self.chain_sel = {}

    def bad(self, why):
        if len(self.why) < 5:
            self.why.append(why)

    def inF(self, c):
        return 2 <= c < self.fs

    def vok(self, v):
        c = self.c(v)
        return self.inF(c) or c in self.nx

    def vsok(self, vs):
        return all(self.vok(v) for v in vs)

    def stat_imm(self, c, imm):
        w = self.stat.get(c)
        return self.inF(c) and w is not None and w[0] == 'k' and E.imm_ok(self.X, w[1], w[2], imm)

    def stat_fpg(self, c, e):
        w = self.stat.get(c)
        return self.inF(c) and w == ('fpg', e)

    def plumbs_ok(self, ps):
        for p in ps:
            if p[0] == 'const':
                ok = self.stat_imm(p[1], ('lit', p[2], p[3]))
            elif p[0] == 'gp':
                ok = self.stat_imm(p[1], ('gp', p[2]))
            elif p[0] == 'selfFp':
                ok = self.stat_fpg(p[1], p[2]) and self.stat_fpg(p[2], 0)
            else:
                ok = True
            if not ok:
                return False
        return True

    def selfs(self, f):
        P = self.plumbsP.get(self.stable.get(f, f))
        return P['env'] if P else []

    def site_by(self, args, rets):
        for s in self.P['sites']:
            if list(s[0]) == list(args) and list(s[1]) == list(rets):
                return s
        return None

    def site_ok(self, args, rets, nfp, tgt, r):
        s = self.site_by(args, rets)
        return s is not None and (s[2], s[4], s[3]) == (nfp, tgt, r)

    def atom_ok(self, s, a):
        k, form = a[0], s['form']
        if k in ('const',):
            return form == 1 or self.vok(a[1])
        if k in ('add', 'mul'):
            return form == 1 or self.vsok([a[1], a[2], a[3]])
        if k == 'copy':
            return self.c(a[1]) == self.c(a[2]) or self.vsok([a[1], a[2]])
        if k == 'load':
            return form == 1 or self.vsok([a[1], a[2]])
        if k in ('assertEq', 'assertInK'):
            return self.vsok([a[1], a[2]])
        if k == 'assertNe':
            return self.vsok([a[1], a[2], a[3]])
        if k == 'rangeCheck':
            return self.vsok([a[1], a[2], a[5]]) and self.inF(self.c(a[3])) and self.inF(self.c(a[4]))
        if k == 'keccak':
            return self.vsok(a[1]) and self.vsok(a[2])
        if k == 'frameAddr':
            return self.vok(a[1])
        if k == 'hint':
            return True
        if k == 'touch':
            return self.vok(a[2]) and self.inF(self.c(a[1]))
        raise ValueError(k)

    def emit_l(self, stmts, st):
        a = st.pc
        self.pend = 0
        sp = []
        outer = (st.fas, st.fas_out)
        st.fas, st.fas_out = [], st.fas + st.fas_out
        for j, x in enumerate(stmts):
            self.last = j + 1 == len(stmts)
            b = st.pc
            self.emit_s(x, st)
            sp.append((b, st.pc))
        self.need(st.chain is None and not st.tail, 45, st)
        self.need(self.fas_ok(st), 48, st)
        st.fas, st.fas_out = outer
        self.spans[id(stmts)] = (a, st.pc, sp)

    def emit_s(self, stmt, st):
        s = st.sites[-1] if st.sites else E.site()
        k = stmt[0]
        # the companion's `pend` before the statement; its blocks start with none
        pend, self.pend = self.pend, 0
        super().emit_s(stmt, st)
        self.pend = 0
        X = self.X
        if k == 'a':
            if not (self.plumbs_ok(s['pre']) and self.atom_ok(s, stmt[1])):
                self.bad(('atom', stmt[1][0]))
        elif k == 'ite':
            cv = stmt[1]
            cs, ts = s['cells'], s['tgts']
            ok = self.plumbs_ok(s['pre']) and self.vok(cv)
            if len(cs) >= 3 and len(ts) >= 2:
                ok = ok and self.stat_imm(cs[0], ('pc', ts[0])) and self.stat_imm(cs[2], ('pc', ts[1]))
            elif cs and ts:
                ok = ok and self.stat_imm(cs[0], ('pc', ts[0]))
            else:
                ok = False
            if not ok:
                self.bad(('ite',))
        elif k == 'match':
            # `matchOk`: chained into (`form` bit 2) exactly when a chain is pending
            xv = stmt[1]
            cs, ts = s['cells'], s['tgts']
            ok = self.vok(xv)
            if s['form'] & 2:
                ok = ok and pend != 0
            elif len(cs) >= 2 and ts:
                ok = ok and pend == 0 and self.plumbs_ok(s['pre']) and self.stat_imm(cs[0], ('pc', ts[0])) and \
                    self.inF(cs[1]) and any(a[0] == xv and a[1] == cs[1] and a[2] == X.tbl_base + s['tbl']
                                            for a in self.P['arms'])
            else:
                ok = False
            # `chainStep`: chained out (`form` bit 1), the chain's checks, `pend` one more than its target cells
            if s['form'] & 1:
                ch = next((c for c in self.P.get('chains', []) if c[1] == xv), None)
                if len(s['chain']) >= 3 and ch is not None:
                    en2, xn, nf = s['chain'][:3]
                    y = ch[3]
                    ok = ok and self.inF(en2) and all(t == en2 for t in ch[2]) and ch[4] == X.tbl_base + nf and \
                        self.c(y) == xn and self.vok(y)
                    self.chain_sel[id(stmt)] = y
                    # `pendOk` past each arm: a target cell left for it
                    ok = ok and len(stmt[2]) <= len(ch[2])
                    self.pend = len(ch[2]) + 1 - len(stmt[2])
                else:
                    ok = False
            self.info[id(stmt)] = s
            if not ok:
                self.bad(('match', s['form']))
        elif k == 'call':
            _, f, args, rets = stmt
            cs = s['cells']
            ok = self.plumbs_ok(s['pre']) and len(cs) >= 2
            if ok:
                nfp, en = cs[0], cs[1]
                ok = (self.stat_imm(en, ('entry', f)) and self.inF(nfp) and self.vsok(args) and self.vsok(rets) and
                      (not s['form'] & 1 or 2 + len(args) in self.selfs(f)) and
                      self.site_ok(args, rets, nfp, 0, X.entry + st.pc - len(rets)))
            if not ok:
                self.bad(('call', f))
        elif k == 'callIf':
            _, cv, f, args = stmt
            cs = s['cells']
            ok = self.plumbs_ok(s['pre'])
            if s['form'] & 4 and len(cs) >= 2:
                nfp, en = cs[0], cs[1]
                ok = ok and (self.stat_imm(en, ('entry', f)) and self.inF(nfp) and self.vok(cv) and self.vsok(args) and
                             not s['form'] & 2 and not (self.loop and f in self.names) and
                             (not s['form'] & 1 or 2 + len(args) in self.selfs(f)) and
                             self.site_ok(args, [], nfp, 0, X.entry + st.pc))
            elif not s['form'] & 4 and len(cs) >= 3:
                scale, nfp, en = cs[0], cs[1], cs[2]
                ok = ok and (self.plumbs_ok(s['mid']) and self.loop and not X.main and
                             self.stat_imm(scale, ('gp', self.fs)) and self.stat_imm(en, ('entry', f)) and
                             self.vok(cv) and self.vsok(args) and
                             (self.stat_fpg(nfp, self.fs) or (nfp == self.fs + 2 + len(args) and
                                                             2 + len(args) in self.selfs(f))) and
                             self.site_by(args, []) is None)
            else:
                ok = False
            if not ok:
                self.bad(('callIf', f, s['form']))
        elif k == 'dispatch':
            _, xv, fs_, args, rets = stmt
            cs, ts = s['cells'], s['tgts']
            ok = self.plumbs_ok(s['pre']) and len(cs) >= 3 and bool(ts)
            if ok:
                nfp, jn, en = cs[0], cs[1], cs[2]
                ok = (self.stat_imm(jn, ('pc', ts[0])) and self.inF(nfp) and self.inF(en) and self.vok(xv) and
                      self.vsok(args) and self.vsok(rets) and self.site_ok(args, rets, nfp, en, X.entry + ts[0]))
            if not ok:
                self.bad(('dispatch',))
        elif k == 'ret':
            vs = stmt[1]
            ok = self.plumbs_ok(s['pre'])
            if X.main:
                ok = ok and bool(s['cells']) and self.stat_imm(s['cells'][0], ('halt',))
            else:
                cells = self.cs(vs)
                ok = ok and self.plumbs_ok(s['mid']) and cells == list(range(2 + self.np, 2 + self.np + len(cells))) \
                    and all(self.inF(c) for c in cells)
            if not ok:
                self.bad(('ret',))

    # the paths' most counts, as the hooks join them
    def cnt_l(self, stmts, out):
        a, b, sp = self.spans[id(stmts)]
        tot = [0] * 6
        for x, (p, q) in zip(stmts, sp):
            tot = _add(tot, self.cnt_s(x, p, q, out))
        return tot

    def cnt_s(self, x, p, q, out):
        """`CplK.hooks`' counts of statement `x` (offsets `p` to `q`): a counted arm adds nothing, its counts and
        closing jumps checked against its row of `Data.cplArms`."""
        if x[0] == 'ite':
            z, n = x[2], x[3]
            za, zb, _ = self.spans[id(z)]
            hd = _cnt(out, p, za)
            if not n:
                return _add(hd, self.cnt_l(z, out))
            na, nb, _ = self.spans[id(n)]
            return _add(hd, _max(_add(self.cnt_l(z, out), _cnt(out, zb, na)), self.cnt_l(n, out)))
        if x[0] == 'match':
            arms = x[2]
            if not arms:
                return _cnt(out, p, q)
            hd = _cnt(out, p, self.spans[id(arms[0])][0])
            cs = self.acs.get(x[1], [])
            best = [0] * 6
            for j, arm in enumerate(arms):
                aa, ab, _ = self.spans[id(arm)]
                nxt = self.spans[id(arms[j + 1])][0] if j + 1 < len(arms) else q
                a = _add(self.cnt_l(arm, out), _cnt(out, ab, nxt))
                if j < len(cs):
                    if any(a[i] > (cs[j][i] if i < len(cs[j]) else 0) for i in range(6)):
                        self.bad(('arm', x[1], j, a, cs[j]))
                else:
                    best = _max(best, a)
            return _add(hd, best)
        return _cnt(out, p, q)


def _sel_l(b, nm, bad, chain_sel):
    for x in b:
        nm = _sel_s(x, nm, bad, chain_sel)
    return nm


def _sel_s(x, nm, bad, chain_sel):
    k = x[0]
    if k == 'a':
        return nm | set(_atom_uses(x[1]))
    if k == 'ite':
        n2 = nm | {x[1]}
        _sel_l(x[2], n2, bad, chain_sel)
        _sel_l(x[3], n2, bad, chain_sel)
        return n2
    if k == 'match':
        if x[1] not in nm:
            bad.append(('selector', x[1]))
        if id(x) in chain_sel and chain_sel[id(x)] not in nm:
            bad.append(('chain selector', chain_sel[id(x)]))
        for arm in x[2]:
            _sel_l(arm, nm, bad, chain_sel)
        return nm
    if k == 'call':
        return nm | set(x[2]) | set(x[3])
    if k == 'callIf':
        return nm | {x[1]} | set(x[3])
    if k == 'dispatch':
        if x[1] not in nm:
            bad.append(('selector', x[1]))
        return nm | set(x[3]) | set(x[4])
    return nm


def _no_ret(stmts):
    for x in stmts:
        if x[0] == 'ret':
            return False
        if x[0] == 'ite' and not (_no_ret(x[2]) and _no_ret(x[3])):
            return False
        if x[0] == 'match' and not all(_no_ret(a) for a in x[2]):
            return False
    return True


def why_not(prog, k, acs=None):
    """Why function `k` fails `emitOkK2C` beyond `emitOkK2` (`[]` when it passes); `acs`: its counted arms
    (`cpl_arms`)."""
    D = prog.D
    if not hasattr(prog, '_plumbs'):
        prog._plumbs = plumbs()
    P = prog._plumbs.get(k)
    if P is None:
        return [('no plumb',)]
    params, body = D['core'][k]
    c = D['comp'][k]
    X = prog.ctx(k)
    sites, fp0 = G.choices(prog, k)
    why = []
    if not (body and body[-1][0] == 'ret' and _no_ret(body[:-1])):
        why.append(('lastOkC',))
    em = Chk(X, c['locs'], D['fs'][k], len(params))
    em.setup(prog, k, P, body, acs)
    if fp0 and not em.stat_fpg(fp0, 0):
        why.append(('fp0',))
    st = em.init(sites, fp0)
    em.emit_l(body, st)
    cnt = em.cnt_l(body, st.out)
    why += em.why
    _sel_l(body, set(params), why, em.chain_sel)
    pm = P['pmax']
    if any(cnt[i] > (pm[i] if i < len(pm) else 0) for i in range(6)):
        why.append(('pmax', cnt, pm))
    return why


def kc_ok(prog, k, acs=None):
    return not why_not(prog, k, acs)


def cpl_arms():
    """The separately counted arms (`Data.cplArms`): by function index, by selector, each arm's counts."""
    t = open(os.path.join(LEAN_VM, 'LeanVM/Guest/Data/CplArms.lean')).read()
    defs = {}
    for m in re.finditer(r'noncomputable def (cplArms\d+_\d+) : List \(List ℕ\) :=\n  data% \((.*?)\[\]\)', t, re.S):
        defs[m.group(1)] = [[int(v) for v in r.split(',')] for r in re.findall(r'\[([\d, ]+)\]', m.group(2))]
    blk = t[t.index('def cplArms :'):]
    rows = re.findall(r'^  (\[.*?\])[,\]]', blk, re.M)
    return {i: {int(x): defs[d] for x, d in re.findall(r'\((\d+), (cplArms\d+_\d+)\)', r)}
            for i, r in enumerate(rows) if r != '[]'}


def main(argv):
    only = argv[argv.index('--only') + 1:] if '--only' in argv else None
    prog = G.Prog(G.load())
    D = prog.D
    order = sorted(D['core'], key=lambda k: D['comp'][k]['entry'])
    arms = cpl_arms()
    n = bad = 0
    for i, k in enumerate(order):
        if only and k not in only:
            continue
        n += 1
        w = why_not(prog, k, arms.get(i + 1))
        if w:
            bad += 1
            print('%s: %s' % (k, w[:3]))
    print('emitOkK2C: %d of %d functions pass completeness\'s checks' % (n - bad, n))


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
