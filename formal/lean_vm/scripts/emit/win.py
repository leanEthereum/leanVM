"""The verified emitter's check of a long function in windows (`Emit/Win.lean`), for `packs.py`.

A function of more than `packs.MAX_FN` instructions is checked as `emitOkK2CLS` is, but by windows of its body's
top-level statements: each window is an equation (`Emit.WinEqCS`, by `kernel_rfl`) from a named state, its own sites
before the closed rest of the sites, to the next named state with its output and table obligations, which a second
check compares with its slice of the code and the jump table (`Emit.emitOkK2CLS_of_winsRCS`). The states are read off
the Python emitter (`emit.py`) at the windows' boundaries. Nothing here is trusted: a wrong state fails the kernel's
check of its window.

Modules, for the one long function of a pack:
* `Pack/<pack>/EmitD.lean`: its choices, context and states;
* `Pack/<pack>/EmitW<i>.lean`: its windows, about `PER_MODULE` instructions a module;
* `Pack/<pack>/EmitWin.lean`: its `emit_cplLS` from the windows, then `emit_ok` and `emit_cuts` as `packs.py` writes
  them for any function."""
import sys

import cplk as K
import emit as E
import gen as G
import sharek as S

# the selectors' bitset (`emitQ`'s `sels`) is a literal of tens of thousands of digits
sys.set_int_max_str_digits(0)

# a window closes at the first top-level statement boundary past this many instructions, or before a statement that
# would take it past `WIN_MAX`
WIN = 3000
WIN_MAX = 6000
# the code's chunks' size (`Compiled.chunkSize`)
CHUNK = 2048
# a module checks its windows one after another, so its memory is its largest window's
PER_MODULE = 12000
# the functions longer than `packs.MAX_FN` that are checked by windows
WINDOWED = ('sp_wots', 'main_loop2', 'verify_sig_lean_sphincs')


def windowed(prog, k, max_fn):
    """Function `k` is checked by windows: longer than `max_fn` instructions, and listed."""
    return prog.D['comp'][k]['count'] > max_fn and k in WINDOWED


def nat(n):
    return str(n)


def imm(m):
    if m[0] == 'lit':
        return '(.lit %d %d)' % (m[1], m[2])
    if m[0] in ('gp', 'pc'):
        return '(.%s %d)' % (m[0], m[1])
    if m[0] == 'entry':
        return '(.entry %d)' % G.BD.fn_id(m[1])
    if m[0] == 'halt':
        return '.halt'
    raise ValueError(m)


OUTS = {1: '.one', 2: '.two', 13: '.all'}


def instr(i):
    k = i[0]
    if k in ('xor', 'mul', 'jump'):
        return '(.%s %d %d %d)' % i
    if k == 'set':
        return '(.set %d %s)' % (i[1], imm(i[2]))
    if k == 'deref':
        return '(.deref %d %d %d .%s)' % i[1:]
    if k == 'slot':
        return '(.slot %d %d %d)' % i[1:]
    if k == 'keccak':
        return '(.keccak %s %s)' % (' '.join(str(x) for x in i[1:9]), kmode(i[9]))
    if k == 'fail':
        return '(.fail %d)' % i[1]
    raise ValueError(i)


def kmode(m):
    """A `KECCAK` mode (`emit.py`'s tuple) as a term."""
    if m[0] == 'cells':
        return '(.cells %s %s %s)' % (bool_(m[1]), bool_(m[2]), OUTS[m[3]])
    win = lambda k, pad: '(.%s %d)' % ('padded' if pad else 'plain', k)
    if m[0] == 'window':
        return '(.window %s %s %s)' % (bool_(m[1]), bool_(m[2]), win(m[3], m[4]))
    return '(.place %s %s)' % (bool_(m[1]), win(m[2], m[3]))


def bool_(b):
    return '.true' if b else '.false'


def trie(d, val):
    """`d` (key to value) as the trie `Check.setF` builds: key `0` at the root, `m + 1` at key `m / 2` of the left
    child for `m` even, of the right one otherwise."""
    root = None

    def ins(node, n, v):
        node = node or [None, None, None]
        if n == 0:
            node[0] = v
        else:
            m = n - 1
            j = 1 if m % 2 == 0 else 2
            node[j] = ins(node[j], m // 2, v)
        return node
    for key in sorted(d):
        root = ins(root, key, d[key])

    def show(node):
        if node is None:
            return '.nil'
        v = '.none' if node[0] is None else '(.some %s)' % val(node[0])
        return '(.node %s %s %s)' % (v, show(node[1]), show(node[2]))
    return show(root)


def lst(xs):
    return '[' + ', '.join(xs) + ']'


def state(st):
    """`st` (the Python emitter's, at a top-level boundary) as an `Emit.St` literal with no sites, output or table
    obligations, which the windows' equations take apart (`Emit.WinEq`)."""
    assert not st.fas_out and st.bad == 0, 'a window boundary with pending outer frame addresses or violations'
    sc = st.sc
    avail = trie(sc.avail, instr)
    loads = trie(sc.loads, lambda l: lst('(%d, %d)' % q for q in reversed(l)))
    fa = trie(sc.fa, lambda f: '(%d, %d, %s)' % (f[0], f[1], bool_(f[2])))
    bnd = trie(sc.bnd, str)
    ch = st.chain
    chain = lst(str(ch[f]) for f in ('jn', 'fp', 'one', 'tJ', 'x', 'nf')) if ch is not None else '[]'
    return ('⟨%d, [], [],\n    ⟨%d, data%% %s,\n      data%% %s,\n      data%% %s,\n      data%% %s⟩,\n    [],\n'
            '    %d,\n    %d,\n    0, %s, %s, %s, []⟩' % (
                st.pc, sc.fp, avail, loads, fa, bnd, st.may, st.must, chain,
                'true' if st.tail else 'false', lst(str(p) for p in reversed(st.fas))))


def snapshots(prog, k):
    """The windows of function `k`: each `(statement offset, code offset, state literal, sites, output, table
    obligations)`, the first state the entry's (`None`), the last entry at the body's end with no window."""
    D = prog.D
    params, body = D['core'][k]
    c = D['comp'][k]
    X = prog.ctx(k)
    sites, fp0 = G.choices(prog, k)
    # each top-level statement's end offset, from a first run
    em = E.Emitter(X, c['locs'], D['fs'][k], len(params))
    st = em.init(sites, fp0)
    ends = []
    for j, s in enumerate(body):
        em.last = j + 1 == len(body)
        em.emit_s(s, st)
        ends.append(st.pc)
    em = E.Emitter(X, c['locs'], D['fs'][k], len(params))
    st = em.init(sites, fp0)
    n = len(sites)
    bounds = [(0, 0, None, 0, 0, 0)]
    for j, s in enumerate(body):
        # past any statement: a window's equation compares completeness's companion under `CS.norm` (`WinEqC`)
        cur = st.pc - bounds[-1][1]
        if j > 0 and (cur >= WIN or (cur > 0 and ends[j] - bounds[-1][1] > WIN_MAX)):
            bounds.append((j, st.pc, state(st), n - len(st.sites), len(st.out), len(st.tbl)))
        em.last = j + 1 == len(body)
        em.emit_s(s, st)
    bounds.append((len(body), st.pc, state(st), n - len(st.sites), len(st.out), len(st.tbl)))
    assert st.pc == c['count'], (k, st.pc, c['count'])
    out = []
    for i, (a, pc, L, ns, no, nt) in enumerate(bounds):
        if i + 1 < len(bounds):
            _, _, _, ns2, no2, nt2 = bounds[i + 1]
            out.append((a, pc, L, sites[ns:ns2], st.out[no:no2][::-1], st.tbl[nt:nt2][::-1]))
        else:
            out.append((a, pc, L, [], [], []))
    return out


def counts(prog, k, at, acs=None):
    """The completeness companion's counts (`CplK.C6`, in `Opcode`'s order) and `pend` past the top-level statements
    before each statement offset in `at`: the sum of each statement's paths' most counts (`cplk.Chk.cnt_s`), the arms
    counted separately (`acs`) apart, and the `pend` the last of them leaves (`cplk.Chk.pend`)."""
    D = prog.D
    if not hasattr(prog, '_plumbs'):
        prog._plumbs = K.plumbs()
    params, body = D['core'][k]
    c = D['comp'][k]
    sites, fp0 = G.choices(prog, k)
    em = K.Chk(prog.ctx(k), c['locs'], D['fs'][k], len(params))
    em.setup(prog, k, prog._plumbs[k], body, acs)
    st = em.init(sites, fp0)
    top = {id(x): j for j, x in enumerate(body)}
    pends = [0] * (len(body) + 1)
    emit_s = em.emit_s

    def emit_top(x, st):
        emit_s(x, st)
        if id(x) in top:
            pends[top[id(x)] + 1] = em.pend
    em.emit_s = emit_top
    em.emit_l(body, st)
    _, _, sp = em.spans[id(body)]
    pre = [[0] * 6]
    for x, (p, q) in zip(body, sp):
        pre.append(K._add(pre[-1], em.cnt_s(x, p, q, st.out)))
    return [(pre[a], pends[a]) for a in at]


def sels(body, acc=0):
    """The values the `match`es and dispatches of `body` select on, as a bitset (`CplK.selsL`)."""
    for s in body:
        if s[0] == 'ite':
            acc = sels(s[3], sels(s[2], acc))
        elif s[0] == 'match':
            acc |= 1 << s[1]
            for a in s[2]:
                acc = sels(a, acc)
        elif s[0] == 'dispatch':
            acc |= 1 << s[1]
    return acc


def named(params, body, at):
    """The selectors named (`CplK.addN`) before each top-level statement offset in `at`, as
    `CplK.hooks` names them."""
    sl = sels(body)

    def add(nm, vs):
        for v in vs:
            if sl >> v & 1:
                nm |= 1 << v
        return nm

    def stmt(nm, x):
        t = x[0]
        if t == 'a':
            return add(nm, K._atom_uses(x[1]))
        if t == 'ite':
            return add(nm, [x[1]])
        if t == 'call':
            return add(add(nm, x[2]), x[3])
        if t == 'callIf':
            return add(nm, [x[1]] + list(x[3]))
        if t == 'dispatch':
            return add(add(nm, x[3]), x[4])
        return nm
    pre = [add(0, params)]
    for x in body:
        pre.append(stmt(pre[-1], x))
    return [pre[a] for a in at]


def next_cells(prog, k):
    """The next frame's cells of the tail call's arguments (`B2C.nextCells`), as `cplk.Chk` has them."""
    D = prog.D
    if not hasattr(prog, '_plumbs'):
        prog._plumbs = K.plumbs()
    params, body = D['core'][k]
    em = K.Chk(prog.ctx(k), D['comp'][k]['locs'], D['fs'][k], len(params))
    em.setup(prog, k, prog._plumbs[k], body)
    return em.nx


def texts(P, k, header, guest, sig_imports, site):
    """The modules of the long function `k` of `P` (`packs.Packs`): `{path: text}` and the module of its `emit_ok`."""
    import os
    import re
    pack = P.pack[k]
    base = 'LeanVM.Guest.Pack.«%s».' % pack
    ws = snapshots(P.prog, k)
    # completeness and sharing ride the windows (`WinEqCS`); `main` is never windowed (`emitOkK2CLS`'s `false 0` below)
    assert k != 'main', 'win.py: main is windowed'
    ns = 'namespace LeanVM.Guest.Fn.«%s»\n\n@[expose] public section\n\n' % k
    end = 'end\nend LeanVM.Guest.Fn.«%s»\n' % k
    out = {}
    # the data: the sites by window, the states, the windows' outputs and table obligations
    data = P.data_text(k)
    chunks = ''.join(
        '/-- `%s`: the sites of window %d. -/\nnoncomputable def emitSitesC%d : List Emit.Site := data%% [\n  %s]\n\n'
        % (k, i, i, ',\n  '.join(site(s) for s in w[3])) for i, w in enumerate(ws[:-1]))
    allc = '/-- `%s`: the emitter\'s choices at its statements, in pre-order, by window. -/\n' % k + \
        'noncomputable def emitSites : List Emit.Site :=\n  List.flatten %s\n\n' % (
            '[' + ', '.join('emitSitesC%d' % i for i in range(len(ws) - 1)) + ', []]')
    data = re.sub(r'/-- `[^`]*`: the emitter\'s choices at its statements, in pre-order\. -/\n'
                  r'noncomputable def emitSites : List Emit\.Site := data% \[\n.*?\]\n\n', lambda _: chunks + allc,
                  data, count=1, flags=re.S)
    assert 'emitSitesC0' in data
    d = ''.join('/-- `%s`: the emitter\'s state at statement %d, offset %d, but its sites, output and table '
                'obligations. -/\nnoncomputable def emitL%d : Emit.St :=\n  %s\n\n' % (k, a, c, i, L)
                for i, (a, c, L, _, _, _) in enumerate(ws) if L is not None)
    d += ''.join('/-- `%s`: window %d\'s output, last first. -/\n'
                 'noncomputable def emitW%d : List Emit.EInstr := data%% [\n  %s]\n\n'
                 % (k, i, i, ',\n  '.join(instr(x) for x in w[4])) +
                 '/-- `%s`: window %d\'s table obligations, last first. -/\n' % (k, i) +
                 'noncomputable def emitT%d : List (ℕ × Emit.Imm) := data%% [\n  %s]\n\n'
                 % (i, ',\n  '.join('(%d, %s)' % (s, imm(m)) for s, m in w[5]))
                 for i, w in enumerate(ws[:-1]))
    ks = counts(P.prog, k, [w[0] for w in ws], P.arms.get(P.j[k]))
    d += ('/-- `%s`: its callees\' self cells, by name. -/\n' % k +
          'def emitSelfs : List (FnId × List ℕ) := %s\n\n' % P.selfs(k) +
          "/-- `%s`: its completeness data, `qOf`'s with the selectors and the tail call's next frame's cells "
          'given (`emitQ_eq`), which each window would compute again. -/\n' % k +
          'noncomputable def emitQ : Emit.CplK.Q :=\n'
          '  { Emit.CplK.qOf core emitChoices plumb emitSelfs (listElementOrDefault Data.cplArms %d []) with\n'
          '    sels := nat_hex%% "%x", nx := %s }\n\n'
          % (P.j[k], sels(P.prog.D['core'][k][1]), lst(map(str, next_cells(P.prog, k)))))
    d += ''.join('/-- `%s`: the completeness counts at window %d. -/\n' % (k, i) +
                 'def emitK%d : Emit.CplK.C6 := ⟨%s⟩\n\n' % (i, ', '.join(map(str, ks[i][0]))) for i in range(len(ws)))
    d += ('/-- `%s`: the named values at the entry. -/\n' % k +
          'noncomputable def emitN0 : ℕ := Emit.CplK.addN emitQ 0 core.params\n\n')
    # the named values as literals: a window's walk leaves them unevaluated (`CplK.hooks` forces
    # nothing), and the kernel compares them with a literal by evaluating them, with a term by
    # unfolding both
    nms = named(*P.prog.D['core'][k], [w[0] for w in ws])
    d += ''.join('/-- `%s`: the named values at window %d. -/\n' % (k, i) +
                 'noncomputable def emitN%d : ℕ := nat_hex%% "%x"\n\n' % (i, nms[i])
                 for i in range(1, len(ws)))
    # sharing's companion at each window (`WinEqCS`): the entry's from `ShareK.c0Of`, the others read off `sharek.py`
    lkc = P.lkc(k)
    D = P.prog.D
    params, body = D['core'][k]
    cs = S.companions(body, params, D['comp'][k]['locs'], G.choices(P.prog, k)[0], P.prog._plumbs[k]['stat'], lkc)
    hexn = lambda n: 'nat_hex%% "%x"' % n
    d += ('/-- `%s`: what sharing\'s companion reads of it. -/\n' % k +
          'noncomputable def emitSQ : Emit.ShareK.SQ :=\n  Emit.ShareK.sqOf core emitChoices plumb '
          '(fun i ↦ Emit.cellC emitCells ⟨[], 0, i⟩) %d\n\n' % lkc +
          '/-- `%s`: sharing\'s companion at the entry. -/\n' % k +
          'noncomputable def emitS0 : Emit.ShareK.SC := Emit.ShareK.c0Of emitSQ (Emit.cellC emitCells) core\n\n')
    d += ''.join('/-- `%s`: sharing\'s companion at window %d. -/\n' % (k, i) +
                 'noncomputable def emitS%d : Emit.ShareK.SC :=\n  ⟨%s,\n    %s,\n    data%% %s, true, false⟩\n\n'
                 % (i, hexn(cs[ws[i][0]][0]), hexn(cs[ws[i][0]][1]),
                    trie(cs[ws[i][0]][2], lambda l: lst('(%d, %d)' % e for e in l)))
                 for i in range(1, len(ws)))
    out[os.path.join(guest, 'Pack', pack, 'EmitD.lean')] = (
        header(base + 'EmitD', 'The verified emitter\'s choices, context and windows of `%s`.' % k) +
        'public import LeanVM.Guest.Emit.WinC\npublic import LeanVM.Guest.Emit.Fast\n'
        'public import LeanVM.Guest.Data.Pows\n' +
        'public import LeanVM.Guest.Data.CplArms\npublic import LeanVM.Guest.Emit.WinS\n' +
        'public import LeanVM.Guest.Pack.«%s».Bundle\n' % pack + 'public import %s\n' % P.core[k] +
        'meta import LeanVM.Guest.DataLit\nmeta import LeanVM.Guest.Packed.NatLit\n' +
        '\nset_option maxRecDepth 100000\n\n' + ns + data + d + end)
    # the windows, in modules of about `PER_MODULE` instructions
    cl = 'Emit.cellC emitCells'
    st = lambda i: ('(Emit.init core.params.length emitCtx.main emitChoices.fp0 [])' if i == 0 else 'emitL%d' % i)
    # the code cut at entry `i`: a chunk of the code (`Bridge.PCut`) and an offset in it, the last the end
    nch = -(-P.prog.D['comp'][k]['count'] // CHUNK)
    cut = lambda i: '(%d, 0)' % nch if i == len(ws) - 1 else '(%d, %d)' % divmod(ws[i][1], CHUNK)
    # the sites of the windows after window `i`, the last entry's none
    rest = lambda i: '[' + ''.join('emitSitesC%d, ' % j for j in range(i + 1, len(ws) - 1)) + '[]]'
    mods, cur, size = [], [], 0
    for i in range(len(ws) - 1):
        n = ws[i + 1][1] - ws[i][1]
        if cur and size + n > PER_MODULE:
            mods.append(cur)
            cur, size = [], 0
        cur.append(i)
        size += n
    if cur:
        mods.append(cur)
    for m, idx in enumerate(mods):
        thms = ''.join(
            '/-- `%s`: its window %d, statements %d to %d, offsets %d to %d. -/\n'
            % (k, i, ws[i][0], ws[i + 1][0], ws[i][1], ws[i + 1][1]) +
            ('theorem emit_w%d : Emit.WinEqCS emitCtx (%s) emitChoices.fs core.params.length emitQ emitSQ\n'
             '    (Emit.seg core.body %d %d) %s emitK%d emitN%d %d emitS%d emitSitesC%d\n    (List.flatten %s)\n'
             '    emitL%d emitK%d emitN%d %d emitS%d emitW%d emitT%d := by\n  unfold Emit.WinEqCS\n'
             '  rw [← Emit.walkPH.kc_eq, ← Emit.Hooks.prod.kc_eq, ← Emit.CplK.hooks.kc_eq, ← Emit.ShareK.hooks.kc_eq]\n  kernel_rfl\n\n'
             % (i, cl, ws[i][0], ws[i + 1][0], st(i), i, i, ks[i][1], i, i, rest(i), i + 1, i + 1, i + 1,
                ks[i + 1][1], i + 1, i, i)) +
            '/-- `%s`: window %d\'s output is the code, its table obligations hold. -/\n' % (k, i) +
            'theorem emit_c%d : (Emit.lockstepK emitCtx (Bridge.slice code.chunks %s %s) (Emit.revK emitW%d []) &&\n'
            '    Emit.tblOkK emitCtx Data.jtTrie emitT%d && Bridge.sliceOk code.chunks %s %s) = true := by\n'
            '  decide +kernel\n\n' % (i, cut(i), cut(i + 1), i, i, cut(i), cut(i + 1))
            for i in idx)
        out[os.path.join(guest, 'Pack', pack, 'EmitW%d.lean' % m)] = (
            header(base + 'EmitW%d' % m, 'The verified emitter\'s windows %d to %d of `%s`.' % (idx[0], idx[-1], k)) +
            'public import %sEmitD\nmeta import LeanVM.KernelRfl\n\nset_option maxRecDepth 100000\n\n'
            'set_option Elab.async false\n\n' % base + ns + thms + end)
    # the check, from the windows
    def chain(i):
        if i == len(ws) - 1:
            return 'trivial'
        return '⟨⟨emit_w%d, emit_c%d, rfl, rfl, by decide⟩,\n      %s⟩' % (i, i, chain(i + 1))
    ents = [(i, '(%d, %s, emitL%d, %s, %s, %s)' % (
        a, cut(i), i, 'emitSitesC%d' % i if i < len(ws) - 1 else '[]', 'emitW%d' % i if i < len(ws) - 1 else '[]',
        'emitT%d' % i if i < len(ws) - 1 else '[]')) for i, (a, c, *_) in enumerate(ws) if i > 0]
    loc_ok = ('/-- `%s`: the values\' cells\' lanes hold its choices\' cells. -/\n' % k +
              'theorem emitCells_ok : Emit.lanesOk emitCells emitChoices.locs = true := by\n  decide +kernel\n\n')
    wl = lst('((%s, emitK%d, emitN%d, %d), emitS%d)' % (e, i, i, ks[i][1], i) for i, e in ents)
    win = (loc_ok +
           "/-- `%s`: its completeness data given is `qOf`'s. -/\n" % k +
           'theorem emitQ_eq : emitQ =\n'
           '    Emit.CplK.qOf core emitChoices plumb emitSelfs (listElementOrDefault Data.cplArms %d []) := by\n'
           '  unfold Emit.CplK.qOf\n  rw [← Emit.selsLK_eq, Emit.nextCells_of_cellsOk (Emit.cellsOk_lanes emitCells_ok)]\n  kernel_rfl\n\n' % P.j[k] +
           '/-- `%s`: its code is the emitted code, and completeness\'s and sharing\'s checks pass, from its '
           'windows. -/\n' % k +
           'theorem emit_cplLS : Emit.emitOkK2CLS emitCtx Data.jtTrie core emitChoices code.code true\n'
           '    (cert.withPows Data.powTree) %s plumb (listElementOrDefault Data.cplArms %d []) emitSelfs\n'
           '    %s\n'
           '    false 0 %d = true :=\n' % (P.sigs(k), P.j[k], P.cells(k)[0], lkc) +
           '  Emit.emitOkK2CLS_of_winsRCS (C := code.chunks) (ch0 := emitSitesC0) (W0 := emitW0)\n'
           '    (T0 := emitT0) (ws := %s)\n' % wl +
           '    emitQ_eq rfl emitCells_ok (Emit.cellsOk_lanes emitCells_ok) (List.isEmpty_iff.mp (by decide +kernel)) rfl\n'
           '    %s\n' % chain(0) +
           # the body's `ret`, returns' and arities' tests in one walk (`bodyK`)
           '    rfl rfl (by decide +kernel) (Emit.hr_of_bodyK (by decide +kernel)) (by decide +kernel)\n'
           '    (by decide +kernel) rfl\n\n' +
           P.cpl_tail(k) +
           P.ok_text(k))
    mod = base + 'EmitWin'
    out[os.path.join(guest, 'Pack', pack, 'EmitWin.lean')] = (
        header(mod, 'The verified emitter\'s check of `%s`, from its windows.' % k) +
        'public import LeanVM.Guest.Emit.PackOk\npublic import LeanVM.Guest.CheckStatic\npublic import '
        'LeanVM.Guest.CheckView\n' +
        'public import LeanVM.Guest.Data.CplArms\n' + sig_imports([k]) +
        ''.join('public import %sEmitW%d\n' % (base, m) for m in range(len(mods))) +
        'meta import LeanVM.KernelRfl\n\nset_option maxRecDepth 100000\n\nset_option Elab.async false\n\n' +
        ns + win + end)
    return out, mod
