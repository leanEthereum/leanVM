"""The Lean modules of `heapall.py`'s certificates (`heapall.py --emit [--check]`): every function's certificate
checked as `CoreMode/HeapModed.lean`'s `CertOk` asks, and the guest's lookups by name.

Per pack (the pack holding the function's core, `coreir.pack_of`), in `CoreMode/Gen/<pack>/`:

* `Sig.lean`: each function's own heap signature `CoreMode.HcSig.«f».sig`, and its runs exempt from its callers' view
  `«f».xpre`, `«f».xpost` where it has some (`heapall.xruns`, `sem.py`);
* `DataC.lean`: each function's certificate `Fn.«f».hcert` and its view of its callees `Fn.«f».csigs`, each entry its
  callee's view (`HeapModed.viewS` at its exempt runs, or its own signature; `heapall.view`);
* `Ok<j>.lean`: `Fn.«f».localOk : HeapAll.LocalOk ..` (`CoreMode/HeapAll.lean`): its heap check by the lean items
  (`GenHL/`, `heaploc.py`), or, where they do not cover it, `heapOkC` in one kernel evaluation, by
  its windows (`GenW/<f>/`, `GenWL/<f>/` for a loop helper, `heapwin.py`), or, for a certificate split at a selector,
  `heapOkC_split` with each arm in one evaluation or by its windows (`GenW/<f>/A<r>/`); its stores, hints, frame run
  cells and callees listed, one evaluation each;
* `Cert.lean`: `Fn.«f».certOk : HeapModed.CertOk (powsOf n) hcertOf semD (csigsOf n) n Fn.«f».core` (`n` its index);
* `Fam.lean`: `Fn.«f».famOk : EndExec.famB hcertOf (xcOf n) (mzOf n) (xpreOf n, xpostOf n) n Fn.«f».core = true`: one
  kernel evaluation, or,
  for a body `mulnz.py` cuts into runs, `EndExec.famB_of` over its checks one evaluation each, its back-solved
  products' check `Res.mulNzC` by its runs (`Fn.«f».mz` in `DataC.lean`, each run's evaluation in `FamR<j>.lean`).

`Gen/Hc.lean`: `CoreMode.hcertOf`, `powsOf`, `csigsOf`, `xcOf`, `mzOf`, `xpreOf`, `xpostOf` (a trie keyed by the
function's index, `HeapAll.idLook`), the semantic data `semD`, each function's `ent_eq`/`hc_eq`/`xpre_eq`/`xpost_eq`. `Gen/CertAll.lean`: `CoreMode.certOk_all` over
`coreProgram`, `main`'s signature facts. `Gen/All.lean`: `CoreMode.famOk_all` and `moded_ref` (`EndExec.moded_of_ref`
applied).
"""
import os, sys, re, glob, collections
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.path.append(os.path.join(HERE, '..'))
import genfiles  # noqa: E402
from pmap import pmap  # noqa: E402
import infer as I  # noqa: E402
sys.modules.setdefault('infer', I)
import callc  # noqa: E402
import coreir  # noqa: E402

GUEST = callc.GUEST
GEN = os.path.join(GUEST, 'CoreMode', 'Gen')
GENW = os.path.join(GUEST, 'CoreMode', 'GenW')
GENWL = os.path.join(GUEST, 'CoreMode', 'GenWL')
GENHL = os.path.join(GUEST, 'CoreMode', 'GenHL')
head = genfiles.header('core-mode/heapall.py --emit')
NS = 'LeanVM.Guest.CoreMode.Gen'
DK = '(by decide +kernel)'
# `heapOkC` decided on its kernel copy (`CoreMode/HeapLocFast.lean`)
DKH = '(by rw [← CoreMode.heapOkC.kc_eq]; decide +kernel)'
# the estimated kernel work (thousands of heartbeats, `heapwin.fn_cost`) of the one-piece heap checks one `Ok` module
# holds at most, and its functions at most
OK_COST, OK_FNS = 200000, 40
# the functions of one chunk of `certOk_all`'s and `famOk_all`'s lists
CHUNK = 100
# the atoms of a heavy function's back-solved products' runs (`mulnz.py`) one `FamR<j>` module checks at most
FAMR_ATOMS = 12000
# a run of one `match` of more atoms is decided by groups of its arms of at most `ARM_ATOMS` atoms each
# (`Res.mnRunB_of_arms`): the kernel's memory over one evaluation grows with the atoms it passes
ARM_SPLIT, ARM_ATOMS = 6000, 3000

DATA_HEADER = """public import LeanVM.Guest.CoreMode.Defs
public import LeanVM.Guest.CoreMode.WitOf
public meta import LeanVM.Guest.DataLit
"""
SIG_HEADER = """public import LeanVM.Guest.CoreMode.Defs

set_option maxRecDepth 100000
set_option linter.all false

namespace LeanVM.Guest.CoreMode.HcSig

@[expose] public section

"""


def sig_ref(k):
    """A function's own heap signature (`Gen/<pack>/Sig.lean`)."""
    return f'CoreMode.HcSig.«{k}».sig'


def fn_ids():
    """Each function's index (`Core.FnId`, `Fn.«k».core.id`): its position in `Data.coreFunctions`, from `1`, as its
    core states it."""
    from compiled import BD
    order = core_order()
    texts = BD.core_texts()
    out = {}
    for i, k in enumerate(order):
        m = re.search(r'^noncomputable def core : Core\.Fn where\n  id := (\d+)$', texts[k], re.M)
        assert m and int(m.group(1)) == i + 1, (k, i + 1)
        out[k] = i + 1
    return out


def xrun_lits(k, R):
    """`k`'s exempt runs (`heapall.xruns`) as Lean lists, `None` where it has none; its own preconditions' runs hold
    the exempt ones (so its callers' view leaves them out, `HeapModed.viewS`)."""
    import heapall
    xs, xp = heapall.xruns(k)
    if not xs and not xp:
        return None
    EM = callc._em()
    np = len(I.CORE[k][0])
    xs = [EM.crun(x, np) for x in xs]
    if any(x not in R[k]['cert'].sig.preR for x in xs):
        raise SystemExit(f'heapall --emit: {k}\'s exempt precondition runs are not its own')
    return ('[%s]' % ', '.join(EM.lrun(x) for x in xs), '[%s]' % ', '.join(EM.lrun(EM.crun(x, np)) for x in xp))


def view_ref(k, R):
    """A caller's view of `k` (`HeapModed.viewS`, or its own signature)."""
    return sig_ref(k) if xrun_lits(k, R) is None else \
        f'HeapModed.viewS {sig_ref(k)} CoreMode.HcSig.«{k}».xpre CoreMode.HcSig.«{k}».xpost'


def sig_file(pack, ks, R):
    """`Gen/<pack>/Sig.lean`: the own heap signatures of the pack's functions `ks`, each with its auxiliary
    declarations, and their exempt runs."""
    EM = callc._em()
    out = [head(f'{NS}.«{pack}».Sig', "The own heap signatures of the pack's functions (`«f».sig`), their runs exempt "
                "from their callers' view (`«f».xpre`, `«f».xpost`).") + SIG_HEADER]
    for k in sorted(ks):
        ax = EM.Aux()
        t = EM.lsig(R[k]['cert'].sig, ax)
        out += [d.replace('def ', f'def «{k}».', 1) for d in ax.defs] + [f'def «{k}».sig : CoreMode.HSig := {t}\n']
        x = xrun_lits(k, R)
        if x is not None:
            out += [f'def «{k}».xpre : List CoreMode.CRun := {x[0]}\n', f'def «{k}».xpost : List CoreMode.CRun := {x[1]}\n']
    out.append('\nend\nend LeanVM.Guest.CoreMode.HcSig\n')
    return ''.join(out)


def ldata(k, r, R, ids):
    """A function's certificate (its signature its own, `Sig.lean`'s) and its view of its callees, each entry its
    callee's view (`heapall.view`), as Lean: `(text, callees)`."""
    import heapall
    EM = callc._em()
    aux, body = EM.lcert(r['cert'], data=True)
    aux = [d for d in aux if not d.startswith('def sig_')]
    assert body.startswith('  sig := ')
    body = f'  sig := {sig_ref(k)}' + body[body.index('\n  reads := '):]
    used = {k}
    cs = []
    for f, h in sorted(r['cs'].items()):
        c = I.callee(f)
        if c not in R or callc.lcsigK(h) != heapall.view_key(c, R):
            raise SystemExit(f'heapall --emit: {k}\'s view of {f} is not its view')
        used.add(c)
        cs.append(f'({ids[c]}, {view_ref(c, R)})')
    cst = ',\n    '.join(cs)
    sep = ' ' if len(cst) < 60 and '\n' not in cst else '\n  '
    return (''.join(f'{d}\n' for d in aux) + f'def hcert : CoreMode.HCert where\n{body}\n'
            f'def csigs : List (FnId × CoreMode.HSig) :={sep}[{cst}]\n'), used


def mz_parts(k, n, rs):
    """A function's back-solved products' check by its runs `rs` (`mulnz.runs`, `Res.mulNzC`): its `DataC` part (the
    values each run but the last states, `Fn.«k».mzN<i>`, `mzK<i>`, and the runs `Fn.«k».mz`), its runs' theorems
    (`Fn.«k».mzRun<i>`, one kernel evaluation each) in groups of at most `FAMR_ATOMS` atoms, and its `Fam.lean` part:
    the other checks one evaluation each, `Fn.«k».mulOk` by the chain of runs, `famOk` by `EndExec.famB_of`."""
    import mulnz
    from compiled import BD
    params, body = BD.core_fn(BD.core_texts()[k])[:2]
    f = f'Fn.«{k}»'

    def vs(r):
        return 'Res.vsOf [%s]' % ', '.join('(%d, %d)' % p for p in r)
    data = ''.join(f'def mzN{i + 1} : List LeanVM.Core.V := {vs(N)}\ndef mzK{i + 1} : List LeanVM.Core.V := {vs(K)}\n'
                   for i, (_, N, K) in enumerate(rs))
    # the values each run states named, as sets (`Res.vsOf`)
    named = [set(params)] + [{x for lo, hi in N for x in range(lo, hi)} for _, N, _ in rs]
    data += ('def mz : List (ℕ × List LeanVM.Core.V × List LeanVM.Core.V) := [' +
             ', '.join(f'({m}, mzN{i + 1}, mzK{i + 1})' for i, (m, _, _) in enumerate(rs)) + ']\n')
    offs = [0]
    for m, _, _ in rs:
        offs.append(offs[-1] + m)
    st = [(f'{f}.core.params', f'(EndExec.nzOf {n})')] + \
        [(f'{f}.mzN{i}', f'{f}.mzK{i}') for i in range(1, len(rs) + 1)]
    groups, cur, c, arm_runs = [], [], 0, ''

    def put(th, x):
        nonlocal cur, c
        if cur and c + x > FAMR_ATOMS:
            groups.append(cur)
            cur, c = [], 0
        cur.append(th)
        c += x
    for i, o in enumerate(offs):
        last = i == len(rs)
        seg = f'({f}.core.body.drop {o})' if last else f'(({f}.core.body.drop {o}).take {rs[i][0]})'
        nxt = ('[]', '[]') if last else st[i + 1]
        ss = body[o:] if last else body[o:o + rs[i][0]]
        x = mulnz.atoms(ss)
        run = f'Res.mnRunB {st[i][0]} {st[i][1]} {seg} {nxt[0]} {nxt[1]} = true'
        if not (len(ss) == 1 and ss[0][0] == 'match' and len(ss[0][2]) > 1 and x > ARM_SPLIT):
            put(f'theorem {f}.mzRun{i} : {run} := by decide +kernel\n', x)
            continue
        # one `match`, by groups of its arms: the values it names past those stated before it (`mzD<i>`)
        data += f'def mzD{i} : List LeanVM.Core.V := {vs([] if last else mulnz.ranges(named[i + 1] - named[i]))}\n'
        arms, a, pf = ss[0][2], 0, f'(Res.armsOf ({seg}.headD (.ret [])))'
        chain = f'(Res.mnArmsB_end {DK})'
        parts = []
        while a < len(arms):
            b, y = 1, mulnz.atoms(arms[a])
            while a + b < len(arms) and y + mulnz.atoms(arms[a + b]) <= ARM_ATOMS:
                y += mulnz.atoms(arms[a + b])
                b += 1
            nm = f'{f}.mzArm{i}_{len(parts)}'
            put(f'theorem {nm} : Res.mnArmsB {st[i][0]} {st[i][1]} (({pf}.drop {a}).take {b}) {f}.mzD{i} = true := '
                'by decide +kernel\n', y)
            parts.append((nm, a, b))
            a += b
        for nm, a, b in reversed(parts):
            chain = f'(Res.mnArmsB_chunk (a := {a}) (b := {b}) {nm}\n    {chain})'
        arm_runs += (f'theorem {f}.mzRun{i} : {run} :=\n  Res.mnRunB_of_arms {DK} {DK}\n    {chain}\n'
                     f'    {DK} {DK}\n')
    groups.append(cur)
    chain = f'(Res.mnChainB_nil {f}.mzRun{len(rs)})'
    for i in reversed(range(len(rs))):
        chain = f'(Res.mnChainB_cons {f}.mzRun{i}\n    {chain})'
    fam = (arm_runs + f'theorem {f}.famRes : resOkF {f}.core (hcertOf {n}) (xcOf {n}) = true := by decide +kernel\n'
           f'theorem {f}.famXc : EndExec.xcB {n} {f}.core.params.length (xcOf {n}) = true := by decide +kernel\n'
           f'theorem {f}.famPar : paramsN {f}.core.params 0 = true := by decide +kernel\n'
           f'theorem {f}.famKind : EndExec.kindB (hcertOf {n}) (xpreOf {n}) {n} {f}.core = true := by decide +kernel\n'
           f'theorem {f}.famTerm : EndExec.termB (hcertOf {n}) {f}.core = true := by decide +kernel\n'
           f'theorem {f}.famLink : EndExec.linkB hcertOf {n} {f}.core = true := by decide +kernel\n'
           f'theorem {f}.famSem : EndExec.semB (hcertOf {n}) (xpreOf {n}) (xpostOf {n}) {n} {f}.core = true := '
           'by decide +kernel\n'
           f'theorem {f}.mulOk : Res.mulNzC (EndExec.nzOf {n}) {f}.core (mzOf {n}) = true := by\n'
           f'  rw [{f}.mz_eq]\n  exact Res.mulNzC_of_chain (List.cons_ne_nil _ _)\n    {chain}\n'
           f'theorem {f}.famOk : EndExec.famB hcertOf (xcOf {n}) (mzOf {n}) (xpreOf {n}, xpostOf {n}) {n} {f}.core = '
           'true :=\n'
           f'  EndExec.famB_of {f}.famRes {f}.famXc {f}.famPar {f}.famKind {f}.famTerm {f}.mulOk {f}.famLink {f}.famSem\n')
    return data, groups, fam


def data_lit(t):
    """The list literals of a data module built as terms (`data%`, `Guest/DataLit.lean`)."""
    return re.sub(r'(:=\n  |\n  [a-z][A-Za-z0-9]* := )\[', r'\1data% [', t)


def sig_of(k, r):
    """The callees' signatures as the check reads them, its own included (`HeapAll.sigL_cons_eq`)."""
    import heapwin
    sigs = {I.callee(f): h for f, h in r['cs'].items()}
    sigs[k] = r['cert'].sig
    return lambda g: sigs.get(I.callee(g), heapwin.C.EMPTY)


def cost_of(R, k):
    """`k`'s estimated one-piece heap check (`heapwin.fn_cost`), a split certificate's `[arm costs]`."""
    import heapwin
    H, sigOf = R[k]['cert'], sig_of(k, R[k])
    if getattr(H, 'arms', None):
        out = []
        for r in range(len(H.arms)):
            with I.at_arm(k, (H.sel, r)):
                out.append(heapwin.fn_cost(k, callc.arm_cert(H, r), sigOf))
        return out
    return heapwin.fn_cost(k, H, sigOf)


# the heap check of each kind of lean items (`HLoc`): the module proving its `HeapCSpec`
HLOC = {'okBody': 'HeapLocSound', 'okSplit': 'HeapLocSound', 'okSel': 'HeapLocSound', 'okLoop': 'HeapLocLoop',
        'okLoopD': 'HeapLocLoop'}


def parts(R, po, names, items):
    """Each function's estimated check (`cost_of`), windows (`window`) and back-solved products' parts (`mz_parts`):
    `({k: cost}, files, {k: windows' module(s)}, {k: mz parts})`, each function's two in worker processes
    (`pmap.py`), the longest bodies first. A function of `items` (its heap check by lean items) has no window, its
    estimate the other checks', which cost about half of its `heapOkC`."""
    import mulnz

    def one(x):
        what, k = x
        if what == 'w':
            c = cost_of(R, k)
            if k in items:
                return (sum(c) if isinstance(c, list) else c) // 2, ({}, None)
            return c, window(R, po, {k: c}, k)
        rs = mulnz.runs(k)
        return mz_parts(k, names[k], rs) if rs else None
    lines = I.D['core_text_lines']
    xs = sorted(((w, k) for k in R for w in ('w', 'mz')), key=lambda x: (-lines.get(x[1], 0), x))
    got = dict(zip(xs, pmap(one, xs)))
    cost, files, wins, mzs = {}, {}, {}, {}
    for k in sorted(R):
        cost[k], (fs, m) = got[('w', k)]
        files.update(fs)
        if m is not None:
            wins[k] = m
        if got[('mz', k)] is not None:
            mzs[k] = got[('mz', k)]
    return cost, files, wins, mzs


def arm_def(k, r, sel, po, base, ns):
    """An arm's namespace for its windows: `core` the function at the arm (`CoreMode.selF`), `hcert` its certificate
    (`HCert.arm`)."""
    return (head(base + '.Def', f'Arm {r} of `{k}`\'s heap check: the function at the arm, its certificate.') +
            'public import LeanVM.Guest.CoreMode.Defs\npublic import LeanVM.Guest.CoreMode.HeapC\n'
            f'public import LeanVM.Guest.Pack.«{po[k][0]}».{po[k][1]}\n'
            f'public import {NS}.«{po[k][0]}».DataC\n\n'
            f'namespace {ns}\n\n@[expose] public section\n\n'
            f'/-- The function at arm {r} of its selector. -/\nnoncomputable def core : Core.Fn := '
            f'CoreMode.selF {sel} {r} Fn.«{k}».core\n\n'
            f'/-- Arm {r}\'s certificate. -/\ndef hcert : CoreMode.HCert := Fn.«{k}».hcert.arm Fn.«{k}».arm{r}\n\n'
            f'end\n\nend {ns}\n')


def window(R, po, cost, k):
    """`k`'s heap check if estimated past `heapwin.BUDGET` (`cost[k]`), in windows (`heapwin.one`): `GenW/<f>/`
    (`GenW/<f>/A<r>/` an arm's, `GenWL/<f>/` a loop helper's), its `Ok.lean` stating `Fn.«f».heap_okW`
    (`Fn.«f».Arm<r>.heap_okW`) at the signatures as `CFun.sigOf` reads them. `(files, its module or {r: module} or
    None)`."""
    import heapwin
    files = {}
    H, sigOf = R[k]['cert'], sig_of(k, R[k])
    pre = sig_ref(k)[:-len('sig')] + 'sig_pre'
    data = f'{NS}.«{po[k][0]}».DataC'
    if getattr(H, 'arms', None):
        mods = {}
        for r in range(len(H.arms)):
            if cost[k][r] <= heapwin.BUDGET:
                continue
            with I.at_arm(k, (H.sel, r)):
                base = 'LeanVM.Guest.CoreMode.GenW.«%s».A%d' % (k, r)
                ns = 'LeanVM.Guest.Fn.«%s».Arm%d' % (k, r)
                gen = dict(root='LeanVM.Guest.CoreMode.GenW', sub='HeapWG', final='heap_okW', base=base, ns=ns,
                           lpre='a%d_' % r, one=True, pre=pre, data=[data, base + '.Def'], names=sorted(R[k]['cs']))
                d = os.path.join(GENW, k, 'A%d' % r)
                arm = {os.path.join(d, 'Def.lean'): arm_def(k, r, H.sel, po, base, ns)}
                arm.update((os.path.join(d, name + '.lean'), text)
                           for name, text in heapwin.one(k, callc.arm_cert(H, r), sigOf, po, gen))
                first = 'CxD0' if os.path.join(d, 'CxD0.lean') in arm else 'Cx'
                files.update(genfiles.merge(arm, {os.path.join(d, first + '.lean'): (
                    f'{base}.{first}', None, [os.path.join(d, 'Def.lean'), os.path.join(d, first + '.lean')])}, None))
                mods[r] = base + '.Ok'
        return files, mods or None
    if cost[k] <= heapwin.BUDGET:
        return files, None
    loop = k in I.IS_LOOP
    root = 'LeanVM.Guest.CoreMode.' + ('GenWL' if loop else 'GenW')
    gen = dict(root=root, sub='HeapWL' if loop else 'HeapWG', final='heap_okW', pre=pre, data=[data],
               names=sorted(R[k]['cs']))
    for name, text in heapwin.one(k, H, sigOf, po, gen):
        files[os.path.join(GENWL if loop else GENW, k, name + '.lean')] = text
    return files, f'{root}.«{k}».Ok'


def heap_proof(k, H, wins, items):
    """`Fn.«k».heap_ok`'s proof: its lean items' (`items`: each function's module and check), or `heapOkC`'s in one
    kernel evaluation, by its windows, or by a split's shared checks and each arm's."""
    if k in items:
        return f'HeapAll.spec_of_sigOfL (CoreMode.HLoc.{items[k][1]}_spec Fn.«{k}».heap_okL)'
    if getattr(H, 'arms', None):
        arms = 'CoreMode.selArmsOk_nil'
        for r in reversed(range(len(H.arms))):
            prf = f'Fn.«{k}».Arm{r}.heap_okW' if r in wins.get(k, {}) else DK
            arms = f'(CoreMode.selArmsOk_cons {prf}\n    {arms})'
        return f'HeapAll.spec_of_sigOfL (CoreMode.heapOkC_spec (CoreMode.heapOkC_split {DK}\n    {arms}))'
    if k in wins:
        return f'HeapAll.spec_of_sigOfL (CoreMode.heapOkC_spec Fn.«{k}».heap_okW)'
    return f'HeapAll.spec_of_sigOfL (CoreMode.heapOkC_spec {DKH})'


def ok_text(k):
    """`Fn.«k».localOk` and its parts."""
    f = f'Fn.«{k}»'
    return (f'theorem {f}.heap_ok : CoreMode.HeapCSpec {f}.pows (HeapModed.sigL (({f}.core.id, {f}.hcert.sig) :: '
            f'{f}.csigs)) {f}.core {f}.hcert :=\n  {{prf}}\n'
            f'theorem {f}.ghost_ok : CoreMode.noGhost {f}.core = true := by\n'
            f'  rw [← CoreMode.HLoc.noGhostF_eq rfl]; decide +kernel\n'
            f'theorem {f}.called_ok : HeapModed.calledInB (({f}.core.id, {f}.hcert.sig) :: {f}.csigs) {f}.core.body = '
            f'true := by decide +kernel\n'
            f'theorem {f}.stores_ok : Compiler.storesNamedB (fun d p off ↦ ({f}.hcert.readWit d p off).isSome) {f}.core = '
            f'true := by decide +kernel\n'
            f'theorem {f}.hints_ok : HeapModed.hintsLenB {f}.core = true := by decide +kernel\n'
            f'theorem {f}.fasIn_ok : HeapModed.fasInRunB {f}.hcert {f}.core = true := by decide +kernel\n'
            f'theorem {f}.faOrd_ok : CoreMode.faOrdB {f}.hcert {f}.core = true := by decide +kernel\n'
            f'theorem {f}.localOk : HeapAll.LocalOk {f}.pows {f}.hcert {f}.csigs {f}.core :=\n'
            f'  ⟨{f}.heap_ok, {f}.ghost_ok, {f}.called_ok, Exec.PowTree.ok_of_okW {f}.pows_ok, {f}.stores_ok, {f}.hints_ok, '
            f'{f}.fasIn_ok, rfl, {f}.faOrd_ok⟩\n\n')


def groups(ks, cost):
    """The pack's functions `ks` in `Ok` modules: at most `OK_FNS` each, their one-piece checks at most `OK_COST`."""
    out, cur, c = [], [], 0
    for k in ks:
        x = sum(cost[k]) if isinstance(cost[k], list) else cost[k]
        if cur and (len(cur) >= OK_FNS or c + x > OK_COST):
            out.append(cur)
            cur, c = [], 0
        cur.append(k)
        c += x
    return out + ([cur] if cur else [])


def trie(ents):
    """A `Trie` literal of `{key: text}` (`Exec.Trie`: key `0` at the root, `2m+1` at key `m` of the left child,
    `2m+2` at key `m` of the right one)."""
    root = {}
    for n, t in ents.items():
        node = root
        while n:
            node = node.setdefault('l' if n % 2 else 'r', {})
            n = n // 2 if n % 2 else n // 2 - 1
        assert 'v' not in node
        node['v'] = t

    def lit(node):
        if not node:
            return '.nil'
        v = f'(some {node["v"]})' if 'v' in node else 'none'
        return f'(.node {v} {lit(node.get("l"))} {lit(node.get("r"))})'
    return lit(root)


def core_order():
    """The core functions in `Data.coreFunctions`' order, by key."""
    t = open(os.path.join(GUEST, 'Data', 'Core.lean'), encoding='utf-8').read()
    body = t[t.index('noncomputable def coreFunctions'):].split('\n\n', 1)[0]
    return re.findall(r'Fn\.«([^»]+)»\.core', body)


def files_of(R):
    """The modules of the certificates `R`, `{path: text}`, how many functions are checked in windows and how many by
    lean items."""
    import heaploc
    po = coreir.pack_of()
    import compiled
    home = compiled.fn_pows()[1]
    order = core_order()
    if sorted(order) != sorted(R):
        raise SystemExit('heapall --emit: the certificates are not the core functions\'s (missing: %s)' %
                         sorted(set(order) - set(R))[:8])
    names = fn_ids()
    packs = collections.defaultdict(list)
    for k in sorted(R):
        packs[po[k][0]].append(k)
    fns, _ = heaploc.collect(R, home)
    hl, mods = heaploc.files_of(fns)
    items = {f.k: (mods[f.k], f.check) for f in fns}
    cost, files, wins, mzs = parts(R, po, names, items)
    files.update(hl)
    for pack, ks in sorted(packs.items()):
        files[os.path.join(GEN, pack, 'Sig.lean')] = sig_file(pack, ks, R)
        out, used = [], set()
        for k in ks:
            t, u = ldata(k, R[k], R, names)
            used |= u
            t += mzs[k][0] if k in mzs else ''
            out.append(f'\nnamespace LeanVM.Guest.Fn.«{k}»\n@[expose] public section\n{t}\nend\nend LeanVM.Guest.Fn.«{k}»\n')
        imps = ''.join(f'public import {NS}.«{q}».Sig\n' for q in sorted({po[c][0] for c in used}))
        if any(k in mzs for k in ks):
            imps += 'public import LeanVM.Guest.CoreMode.Fam.MulNzC\n'
        files[os.path.join(GEN, pack, 'DataC.lean')] = data_lit(
            head(f'{NS}.«{pack}».DataC', f'The heap certificates of `{ks[0]}` and {len(ks) - 1} more, their views of '
                 f'their callees\' heap signatures.') + DATA_HEADER + 'public import LeanVM.Guest.CoreMode.HeapView\n' + imps +
            '\nset_option maxRecDepth 100000\nset_option linter.all false\n' + ''.join(out))
        oks = []
        for j, g in enumerate(groups(ks, cost)):
            mod = f'{NS}.«{pack}».Ok{j}'
            oks.append(mod)
            wm = sorted({x for k in g for x in ([wins[k]] if isinstance(wins.get(k), str) else
                                                 list(wins.get(k, {}).values()))})
            hm = {f'LeanVM.Guest.CoreMode.{HLOC[items[k][1]]}' if k in items else 'LeanVM.Guest.CoreMode.HeapLocFast'
                  for k in g} | {items[k][0] for k in g if k in items} | {'LeanVM.Guest.CoreMode.HeapLocPre'}
            imps = (f'public import LeanVM.Guest.CoreMode.HeapAll\npublic import {NS}.«{pack}».DataC\n' +
                    ''.join(f'public import {m}\n' for m in sorted(hm)) +
                    ''.join(f'public import LeanVM.Guest.Pack.«{q}».{c}\n' for q, c in sorted({po[k] for k in g})) +
                    ''.join(f'public import {m}\n' for m in sorted({genfiles.pack_module('CoreMode.Pows', home[k])
                                                                     for k in g})) +
                    ''.join(f'public import {w}\n' for w in wm))
            # a split's proof unifies its arms with the certificate's (`selArmsOk_cons`), unfolding the certificate:
            # past the default heartbeats on a large one (open_stacked's frame cells), so unbounded, as GuestKernelM's
            body = ''.join(('set_option maxHeartbeats 0 in\n' if getattr(R[k]['cert'], 'arms', None) else '') +
                           ok_text(k).replace('{prf}', heap_proof(k, R[k]['cert'], wins, items)) for k in g)
            files[os.path.join(GEN, pack, f'Ok{j}.lean')] = (
                head(mod, f'The own checks of `{g[0]}` and {len(g) - 1} more (`HeapAll.LocalOk`).') + imps +
                '\nset_option maxRecDepth 100000\nset_option linter.all false\n\nnamespace LeanVM.Guest\n\n'
                'open LeanVM.Guest.CoreMode\n\n@[expose] public section\n\n' + body + 'end\n\nend LeanVM.Guest\n')
        cert = []
        for k in ks:
            f = f'Fn.«{k}»'
            ag = 'HeapAll.agree_nil'
            for c in reversed(sorted(R[k]['cs'])):
                g = f'Fn.«{I.callee(c)}»'
                vw = 'viewOf_nil' if xrun_lits(I.callee(c), R) is None else 'viewOf_eq'
                ag = f'(HeapAll.agree_cons (HeapModed.{vw} {g}.hc_eq {g}.xpre_eq {g}.xpost_eq)\n    {ag})'
            cert.append(f'theorem {f}.certOk : HeapModed.CertOk (powsOf {names[k]}) hcertOf semD (csigsOf {names[k]}) '
                        f'{names[k]} {f}.core :=\n  HeapAll.certOk_of_local {f}.hc_eq (congrArg HeapAll.HcEnt.pows '
                        f'{f}.ent_eq)\n    (congrArg HeapAll.HcEnt.csigs {f}.ent_eq) rfl {f}.localOk\n    {ag}\n\n')
        files[os.path.join(GEN, pack, 'Cert.lean')] = (
            head(f'{NS}.«{pack}».Cert', f'The heap certificates of `{ks[0]}` and {len(ks) - 1} more checked '
                 '(`HeapModed.CertOk`).') + f'public import {NS}.Hc\n' + ''.join(f'public import {o}\n' for o in oks) +
            '\nset_option maxRecDepth 100000\nset_option linter.all false\n\nnamespace LeanVM.Guest\n\n'
            'open LeanVM.Guest.CoreMode\n\n@[expose] public section\n\n' + ''.join(cert) + 'end\n\nend LeanVM.Guest\n')
        fam = ''.join(mzs[k][2] if k in mzs else
                      f'theorem Fn.«{k}».famOk : EndExec.famB hcertOf (xcOf {names[k]}) (mzOf {names[k]}) '
                      f'(xpreOf {names[k]}, xpostOf {names[k]}) {names[k]} Fn.«{k}».core = true := by decide +kernel\n'
                      for k in ks)
        rmods = []
        for k in ks:
            for th in (mzs[k][1] if k in mzs else []):
                mod = f'{NS}.«{pack}».FamR{len(rmods)}'
                rmods.append(mod)
                files[os.path.join(GEN, pack, f'FamR{len(rmods) - 1}.lean')] = (
                    head(mod, f'Runs of `{k}`\'s back-solved products\' check (`Res.mnRunB`).') +
                    f'public import {NS}.«{pack}».DataC\npublic import LeanVM.Guest.EndExecCoreNode\n'
                    f'public import LeanVM.Guest.Pack.«{po[k][0]}».{po[k][1]}\n'
                    '\nset_option maxRecDepth 100000\nset_option linter.all false\n\nnamespace LeanVM.Guest\n\n'
                    'open LeanVM.Guest.CoreMode\n\n@[expose] public section\n\n' + ''.join(th) +
                    '\nend\n\nend LeanVM.Guest\n')
        files[os.path.join(GEN, pack, 'Fam.lean')] = (
            head(f'{NS}.«{pack}».Fam', f'The family checks of `{ks[0]}` and {len(ks) - 1} more (`EndExec.famB`).') +
            f'public import {NS}.Hc\npublic import LeanVM.Guest.EndExecCoreNode\n' +
            ''.join(f'public import LeanVM.Guest.Pack.«{q}».{c}\n' for q, c in sorted({po[k] for k in ks})) +
            ''.join(f'public import {r}\n' for r in rmods) +
            '\nset_option maxRecDepth 100000\nset_option linter.all false\n\nnamespace LeanVM.Guest\n\n'
            'open LeanVM.Guest.CoreMode\n\n@[expose] public section\n\n' + fam + '\nend\n\nend LeanVM.Guest\n')

    def mz(k):
        return f'Fn.«{k}».mz' if k in mzs else '[]'

    def xr(k, which):
        return '[]' if xrun_lits(k, R) is None else f'CoreMode.HcSig.«{k}».{which}'

    def entT(k):
        return f'⟨Fn.«{k}».hcert, Fn.«{k}».pows, Fn.«{k}».csigs, {mz(k)}, {xr(k, "xpre")}, {xr(k, "xpost")}⟩'
    ent = trie({names[k]: entT(k) for k in R})
    eqs = ''.join(f'theorem Fn.«{k}».ent_eq : CoreMode.hcEnt {names[k]} = {entT(k)} :=\n  HeapAll.idLook_eq (by kernel_rfl)\n'
                  f'theorem Fn.«{k}».hc_eq : CoreMode.hcertOf {names[k]} = Fn.«{k}».hcert := '
                  f'congrArg HeapAll.HcEnt.hcert Fn.«{k}».ent_eq\n'
                  f'theorem Fn.«{k}».xpre_eq : CoreMode.xpreOf {names[k]} = {xr(k, "xpre")} := '
                  f'congrArg HeapAll.HcEnt.xpre Fn.«{k}».ent_eq\n'
                  f'theorem Fn.«{k}».xpost_eq : CoreMode.xpostOf {names[k]} = {xr(k, "xpost")} := '
                  f'congrArg HeapAll.HcEnt.xpost Fn.«{k}».ent_eq\n' +
                  (f'theorem Fn.«{k}».mz_eq : CoreMode.mzOf {names[k]} = Fn.«{k}».mz := '
                   f'congrArg HeapAll.HcEnt.mz Fn.«{k}».ent_eq\n' if k in mzs else '') for k in sorted(R))
    files[os.path.join(GEN, 'Hc.lean')] = (
        head(f'{NS}.Hc', 'Every function\'s heap certificate, powers of `g` and view of its callees, by index.') +
        'public import LeanVM.Guest.CoreMode.HeapAll\n'
        'public import LeanVM.Guest.CoreMode.Gen.FnData\n' +
        ''.join(f'public import {NS}.«{p}».DataC\n' for p in sorted(packs)) +
        'meta import LeanVM.KernelRfl\n' +
        ''.join(f'public import {m}\n' for m in sorted({genfiles.pack_module('CoreMode.Pows', home[k]) for k in R})) +
        '\nset_option maxRecDepth 100000\nset_option linter.all false\n\nnamespace LeanVM.Guest.CoreMode\n\n'
        'open LeanVM.Guest.Exec (Trie PowTree)\n\n@[expose] public section\n\n'
        '/-- Every function\'s entry, keyed by its index (`FnId`). -/\n'
        f'noncomputable def hcEntT : Trie HeapAll.HcEnt :=\n  {ent}\n\n'
        '/-- A function\'s entry. -/\nnoncomputable def hcEnt (f : FnId) : HeapAll.HcEnt := '
        'HeapAll.idLook hcEntT default f\n\n'
        '/-- **A function\'s heap certificate.** -/\nnoncomputable def hcertOf (f : FnId) : HCert := (hcEnt f).hcert\n\n'
        '/-- A function\'s powers of `g`. -/\nnoncomputable def powsOf (f : FnId) : PowTree := (hcEnt f).pows\n\n'
        '/-- A function\'s view of its callees\' signatures, its own first. -/\n'
        'noncomputable def csigsOf (f : FnId) : List (FnId × HSig) := (f, (hcertOf f).sig) :: (hcEnt f).csigs\n\n'
        '/-- A function\'s frame cells holding parameters whose exponent bounds below `2^62` every call site carries '
        '(`FnReg.expCarry`, `EndExec.xcB`). -/\n'
        'noncomputable def xcOf (f : FnId) : List ℕ :=\n'
        '  (FnReg.expCarry.filter fun c ↦ c.1 == f && Nat.ble c.2.2.2 (2 ^ 62)).map fun c ↦ 2 + c.2.1\n\n'
        '/-- The runs a function\'s back-solved products\' check is split into (`Res.mulNzC`). -/\n'
        'noncomputable def mzOf (f : FnId) : List (ℕ × List Core.V × List Core.V) := (hcEnt f).mz\n\n'
        '/-- The runs of a function\'s preconditions its semantic contract writes at its entry, left out of its callers\' '
        'view (`HeapModed.SemD.xpre`). -/\n'
        'noncomputable def xpreOf (f : FnId) : List CRun := (hcEnt f).xpre\n\n'
        '/-- The runs its semantic contract writes at its return, added to its callers\' view (`HeapModed.SemD.xpost`). -/\n'
        'noncomputable def xpostOf (f : FnId) : List CRun := (hcEnt f).xpost\n\n'
        '/-- **The guest\'s semantic data** (`EndExec.semDOf`): the registry\'s contracts and ghost words that are values '
        'of a body, the exempt runs. -/\n'
        'noncomputable def semD : HeapModed.SemD :=\n'
        '  ⟨fun f ↦ FnReg.sems.lookup f, xpreOf, xpostOf, fun f ↦ FnReg.vgLoops.lookup f⟩\n\n'
        'end\n\nend LeanVM.Guest.CoreMode\n\nnamespace LeanVM.Guest\n\n@[expose] public section\n\n' + eqs +
        '\nend\n\nend LeanVM.Guest\n')
    files.update(all_files(order, names, sorted(packs)))
    return files, len(wins), len(items)


def write(files, nfn, nwin, nitems, check):
    """`files_of`'s modules (of `nfn` functions, `nwin` windowed, `nitems` by lean items) written, the others of the generated directories
    removed (`genfiles.sync`); `check`: none, failing if one would be."""
    have = (glob.glob(os.path.join(GEN, '*', 'Sig.lean')) + glob.glob(os.path.join(GEN, '*', 'DataC.lean')) +
            glob.glob(os.path.join(GEN, '*', 'DataLC.lean')) + glob.glob(os.path.join(GEN, '*', 'Ok*.lean')) +
            glob.glob(os.path.join(GEN, '*', 'Cert.lean')) + glob.glob(os.path.join(GEN, '*', 'Fam.lean')) +
            glob.glob(os.path.join(GEN, '*', 'FamR*.lean')) +
            glob.glob(os.path.join(GEN, 'Hc.lean')) + glob.glob(os.path.join(GEN, 'CertAll.lean')) +
            glob.glob(os.path.join(GEN, 'All.lean')) +
            glob.glob(os.path.join(GENW, '**', '*.lean'), recursive=True) +
            glob.glob(os.path.join(GENHL, '**', '*.lean'), recursive=True) +
            glob.glob(os.path.join(GENWL, '**', '*.lean'), recursive=True))
    stale = genfiles.sync(files, have, check)
    print('heapall: %d functions, %d windowed, %d by lean items, %d files, %d lines' % (
        nfn, nwin, nitems, len(files), sum(t.count('\n') for t in files.values())) +
          ((', stale: %d' % len(stale)) if check else ''))
    genfiles.fail_if_stale(stale, check)


def all_files(order, names, packs):
    """`Gen/CertAll.lean`: `certOk_all`, `main`'s signature facts; `Gen/All.lean`: `famOk_all`, `moded_ref`."""
    chunks = [order[i:i + CHUNK] for i in range(0, len(order), CHUNK)]
    opn = '\nset_option maxRecDepth 100000\nset_option linter.all false\n\nnamespace LeanVM.Guest.CoreMode\n\n' \
          '@[expose] public section\n\n'

    def guards(*ts):
        return '\n'.join(f'/-- info: \'LeanVM.Guest.CoreMode.{t}\' depends on axioms: [propext, Classical.choice, '
                         f'Quot.sound] -/\n#guard_msgs in\n#print axioms LeanVM.Guest.CoreMode.{t}\n' for t in ts)

    def mem(what, stmt, thm):
        out = []
        for i, ch in enumerate(chunks):
            t = 'HeapAll.all_nil'
            for k in reversed(ch):
                t = f'(HeapAll.all_cons Fn.«{k}».{thm}\n    {t})'
            out.append(f'theorem {what}Chunk{i} : ∀ fn ∈ coreChunk{i}, {stmt} :=\n  {t}\n\n')
        t = f'{what}Chunk{len(chunks) - 1}'
        for i in reversed(range(len(chunks) - 1)):
            t = f'HeapAll.all_append {what}Chunk{i} ({t})'
        out.append(f'theorem {what}Mem : ∀ fn ∈ coreProgram, {stmt} := by\n  rw [coreProgram_chunks]\n  exact {t}\n\n')
        return out
    cert = [head(f'{NS}.CertAll', 'Every function\'s heap certificate checked (`certOk_all`), `main`\'s signature '
                 'facts.') +
            ''.join(f'public import {NS}.«{p}».Cert\n' for p in packs) + 'public import LeanVM.Guest.CoreData\n' + opn]
    for i, ch in enumerate(chunks):
        cert.append(f'/-- Functions {i * CHUNK} to {i * CHUNK + len(ch) - 1} of the core program. -/\n'
                    f'noncomputable def coreChunk{i} : List Core.Fn :=\n  [' +
                    ',\n    '.join(f'Fn.«{k}».core' for k in ch) + ']\n\n')
    app = f'coreChunk{len(chunks) - 1}'
    for i in reversed(range(len(chunks) - 1)):
        app = f'coreChunk{i} ++ ({app})'
    cert.append(f'theorem coreProgram_chunks : coreProgram = {app} := rfl\n\n')
    cert += mem('cert', 'HeapModed.CertOk (powsOf fn.id) hcertOf semD (csigsOf fn.id) fn.id fn', 'certOk')
    cert.append(
        '/-- **Every function\'s heap certificate checks** at its view of its callees, their views. -/\n'
        'theorem certOk_all : ∀ f fn, coreProgram.find? f = some fn →\n'
        '    HeapModed.CertOk (powsOf f) hcertOf semD (csigsOf f) f fn :=\n'
        '  HeapAll.found_of_all (Q := fun f fn ↦ HeapModed.CertOk (powsOf f) hcertOf semD (csigsOf f) f fn) certMem\n\n'
        'theorem main_gw : (hcertOf 1).sig.gw = [] := by decide +kernel\n'
        '/-- `main` needs the public words `g^0`, `g^1` only (`EndExec.root_of_pub`). -/\n'
        'theorem main_pre : ∀ c ∈ (hcertOf 1).sig.pre, c.bases = [] ∧ c.off < 2 := by decide +kernel\n'
        'theorem main_preR : (hcertOf 1).sig.preR = [] := by decide +kernel\n'
        'theorem main_preP : (hcertOf 1).sig.preP = [] := by decide +kernel\n'
        'theorem main_prePR : (hcertOf 1).sig.prePR = [] := by decide +kernel\n\n'
        'end\n\nend LeanVM.Guest.CoreMode\n\n' + guards('certOk_all'))
    fam = [head(f'{NS}.All', 'Every function\'s family checks (`famOk_all`); the guest\'s tree moded (`moded_ref`).') +
           f'public import {NS}.CertAll\n' + ''.join(f'public import {NS}.«{p}».Fam\n' for p in packs) + opn]
    fam += mem('fam', 'EndExec.famB hcertOf (xcOf fn.id) (mzOf fn.id) (xpreOf fn.id, xpostOf fn.id) fn.id fn = true',
               'famOk')
    fam.append(
        '/-- **Every function\'s family checks** (`EndExec.famB`). -/\n'
        'theorem famOk_all : ∀ f fn, coreProgram.find? f = some fn →\n'
        '    EndExec.famB hcertOf (xcOf f) (mzOf f) (xpreOf f, xpostOf f) f fn = true :=\n'
        '  HeapAll.found_of_all (Q := fun f fn ↦ EndExec.famB hcertOf (xcOf f) (mzOf f) (xpreOf f, xpostOf f) f fn = true)\n'
        '    famMem\n\n'
        '/-- **The honest tree is moded** (`EndExec.moded_of_ref` at the guest\'s certificates). -/\n'
        'theorem moded_ref {r : EndExec.PRef} (hr : r.Ok) : r.T.Moded coreProgram :=\n'
        '  EndExec.moded_of_ref (xpreOf := xpreOf) (xpostOf := xpostOf) hr certOk_all famOk_all main_gw main_pre\n'
        '    main_preR main_preP main_prePR\n\n'
        'end\n\nend LeanVM.Guest.CoreMode\n\n' + guards('famOk_all', 'moded_ref'))
    return {os.path.join(GEN, 'CertAll.lean'): ''.join(cert), os.path.join(GEN, 'All.lean'): ''.join(fam)}
