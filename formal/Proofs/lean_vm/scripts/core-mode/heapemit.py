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
  `heapOkC_split` with each arm in one evaluation or by its windows (`GenW/<f>/A<r>/`); its hints, frame run cells
  and callees in one walk (`HeapModed.walkB`);
* `Names.lean`: `Fn.«f».names_ok`: its stores and its back-solved products' factors (`Compiler.storesNamedB`,
  `Res.mulNzB`) in one pass of its named values (`Res.namePassB`, its hints `namepass.py`'s);
* `Cert.lean`: `Fn.«f».certOk : HeapModed.CertOk (powsOf n) hcertOf semD (csigsOf n) n Fn.«f».core` (`n` its index);
* `Fam.lean`: `Fn.«f».famOk : EndExec.famB hcertOf (xcOf n) (xpreOf n, xpostOf n) n Fn.«f».core = true`: the back-solved
  products' check from `names_ok`, each of the others its own kernel evaluation (`EndExec.famRest_of`: decided
  together they cost more), the semantic one on its kernel form (`EndExec.semBK`); a certificate of more than `RES_RUN`
  residuals has its residuals' check in runs (`Fn.«f».res_r{i}`, `Fn.«f».res_ok`).

`Gen/Hc.lean`: `CoreMode.hcertOf`, `powsOf`, `csigsOf`, `xcOf`, `xpreOf`, `xpostOf` (a trie keyed by the
function's index, `HeapAll.idLook`), the semantic data `semD`, a caller's view of a function from its entry (`view_nil`,
`view_eq`), each function's `ent_eq`.
`Gen/CertAll.lean`: `CoreMode.certOk_all` over `coreProgram`, `main`'s signature facts. `Gen/All.lean`: `CoreMode.famOk_all` and `moded_ref` (`EndExec.moded_of_ref`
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
# `EndExec.semB`, decided on its kernel form (`CoreMode/FamK.lean`)
SEMK = '(EndExec.semB_of_K (by decide +kernel))'
# the estimated kernel work (thousands of heartbeats, `heapwin.fn_cost`) of the one-piece heap checks one `Ok` module
# holds at most, and its functions at most
OK_COST, OK_FNS = 200000, 40
# a certificate of more residuals has its residuals' check decided in runs of this many (`CoreMode.resRunB`,
# `resOkF_of_runs`): one evaluation's memory grows with the residuals it meets
RES_RUN = 512
# the atoms after which the walk of a body's named values is cut (`namepass.cuts`), for the same reason
NAMES_PIECE = 50000
# the functions of one chunk of `certOk_all`'s and `famOk_all`'s lists
CHUNK = 100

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
            # an arm starting on its condition (`HCert.rooted`) is passed from that path (`heapc.at_root`)
            with I.at_arm(k, (H.sel, r)), heapwin.C.at_root(H.sel, r, getattr(H, 'rooted', False)):
                out.append(heapwin.fn_cost(k, callc.arm_cert(H, r), sigOf))
        return out
    return heapwin.fn_cost(k, H, sigOf)


# the heap check of each kind of lean items (`HLoc`): the module proving its `HeapCSpec`
HLOC = {'okBody': 'HeapLocSound', 'okSplit': 'HeapLocSound', 'okSel': 'HeapLocSound', 'okLoop': 'HeapLocLoop',
        'okLoopD': 'HeapLocLoop'}


def parts(R, po, items):
    """Each function's estimated check (`cost_of`), windows (`window`) and named values' pass's hints
    (`namepass.hints`, `cuts`): `({k: cost}, files, {k: windows' module(s)}, {k: (atoms, *hints, cuts)})`, each
    function's two in worker processes (`pmap.py`), the longest bodies first. A function of `items` (its heap check by lean items) has no window,
    its estimate the other checks', which cost about half of its `heapOkC`."""
    import namepass

    def one(x):
        what, k = x
        if what == 'n':
            h = namepass.hints(k)
            return (namepass.atoms_of(k), *h, namepass.cuts(k, h, NAMES_PIECE))
        c = cost_of(R, k)
        if k in items:
            return (sum(c) if isinstance(c, list) else c) // 2, ({}, None)
        return c, window(R, po, {k: c}, k)
    lines = I.D['core_text_lines']
    xs = sorted(((w, k) for k in R for w in ('w', 'n')), key=lambda x: (-lines.get(x[1], 0), x))
    got = dict(zip(xs, pmap(one, xs)))
    cost, files, wins, hints = {}, {}, {}, {}
    for k in sorted(R):
        cost[k], (fs, m) = got[('w', k)]
        files.update(fs)
        if m is not None:
            wins[k] = m
        hints[k] = got[('n', k)]
    return cost, files, wins, hints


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
            with I.at_arm(k, (H.sel, r)), heapwin.C.at_root(H.sel, r, getattr(H, 'rooted', False)):
                base = 'LeanVM.Guest.CoreMode.GenW.«%s».A%d' % (k, r)
                ns = 'LeanVM.Guest.Fn.«%s».Arm%d' % (k, r)
                gen = dict(root='LeanVM.Guest.CoreMode.GenW', sub='HeapWG', final='heap_okW', base=base, ns=ns,
                           lpre='a%d_' % r, one=True, pre=pre, data=[data, base + '.Def'], names=sorted(R[k]['cs']))
                if getattr(H, 'rooted', False):
                    gen['path'] = '[.arm %d %d]' % (H.sel, r)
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
            f'theorem {f}.walk_ok : HeapModed.walkB (({f}.core.id, {f}.hcert.sig) :: {f}.csigs) {f}.hcert {f}.core = '
            f'true := by decide +kernel\n'
            f'theorem {f}.faOrd_ok : CoreMode.faOrdB {f}.hcert {f}.core = true := by decide +kernel\n'
            f'theorem {f}.localOk : HeapAll.LocalOk {f}.pows {f}.hcert {f}.csigs {f}.core :=\n'
            f'  ⟨{f}.heap_ok, {f}.ghost_ok, (HeapModed.walkB_sound {f}.walk_ok).1, Exec.PowTree.ok_of_okW {f}.pows_ok,\n'
            f'    Res.namePassB_stores {f}.names_ok, (HeapModed.walkB_sound {f}.walk_ok).2.1,\n'
            f'    (HeapModed.walkB_sound {f}.walk_ok).2.2, rfl, {f}.faOrd_ok⟩\n\n')


def names_text(k, h):
    """`Fn.«k».names_ok`: the pass of its named values (`Res.namePassB`) at its hints and cuts `h`
    (`namepass.hints`, `cuts`)."""
    f, (w0, w1, ks, K, cuts) = f'Fn.«{k}»', h
    prf = ' by decide +kernel'
    if cuts:
        prf = (f'\n  Res.namePassB_of_walk {sum(1 << i for i in ks)} (by kernel_rfl) <|\n' +
               ''.join(f'  Res.nmL_cut {n} {S} (by kernel_rfl) <|\n' for n, S in cuts) + f' {prf}')
    return (f'theorem {f}.names_ok : Res.namePassB (fun d p off ↦ ({f}.hcert.readWit d p off).isSome) {w0} {w1} {ks} {K} '
            f'{f}.core = true :={prf}\n')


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
    """A `Trie` literal of `{key: text}` (key `0` at the root, `2m+1` at key `m` of the left child,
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
    cost, files, wins, hints = parts(R, po, items)
    files.update(hl)
    for pack, ks in sorted(packs.items()):
        files[os.path.join(GEN, pack, 'Sig.lean')] = sig_file(pack, ks, R)
        out, used = [], set()
        for k in ks:
            t, u = ldata(k, R[k], R, names)
            used |= u
            out.append(f'\nnamespace LeanVM.Guest.Fn.«{k}»\n@[expose] public section\n{t}\nend\nend LeanVM.Guest.Fn.«{k}»\n')
        imps = ''.join(f'public import {NS}.«{q}».Sig\n' for q in sorted({po[c][0] for c in used}))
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
            imps = (f'public import LeanVM.Guest.CoreMode.HeapAll\npublic import {NS}.«{pack}».DataC\n'
                    f'public import {NS}.«{pack}».Names\n' +
                    ''.join(f'public import {m}\n' for m in sorted(hm)) +
                    ''.join(f'public import LeanVM.Guest.Pack.«{q}».{c}\n' for q, c in sorted({po[k] for k in g})) +
                    ''.join(f'public import {m}\n' for m in sorted({genfiles.pack_module('CoreMode.Pows', home[k])
                                                                     for k in g})) +
                    ''.join(f'public import {w}\n' for w in wm))
            # a split's proof unifies its arms with the certificate's (`selArmsOk_cons`), unfolding the certificate:
            # past the default heartbeats on a large one (open_stacked's frame cells), so unbounded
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
                vw = 'view_nil' if xrun_lits(I.callee(c), R) is None else 'view_eq'
                ag = f'(HeapAll.agree_cons (CoreMode.{vw} {g}.ent_eq)\n    {ag})'
            cert.append(f'theorem {f}.certOk : HeapModed.CertOk (powsOf {names[k]}) hcertOf semD (csigsOf {names[k]}) '
                        f'{names[k]} {f}.core :=\n  HeapAll.certOk_of_local (congrArg HeapAll.HcEnt.hcert {f}.ent_eq) '
                        f'(congrArg HeapAll.HcEnt.pows {f}.ent_eq)\n    (congrArg HeapAll.HcEnt.csigs {f}.ent_eq) rfl '
                        f'{f}.localOk\n    {ag}\n\n')
        files[os.path.join(GEN, pack, 'Cert.lean')] = (
            head(f'{NS}.«{pack}».Cert', f'The heap certificates of `{ks[0]}` and {len(ks) - 1} more checked '
                 '(`HeapModed.CertOk`).') + f'public import {NS}.Hc\n' + ''.join(f'public import {o}\n' for o in oks) +
            '\nset_option maxRecDepth 100000\nset_option linter.all false\n\nnamespace LeanVM.Guest\n\n'
            'open LeanVM.Guest.CoreMode\n\n@[expose] public section\n\n' + ''.join(cert) + 'end\n\nend LeanVM.Guest\n')
        cores = ''.join(f'public import LeanVM.Guest.Pack.«{q}».{c}\n' for q, c in sorted({po[k] for k in ks}))
        cut = any(hints[k][-1] for k in ks)
        files[os.path.join(GEN, pack, 'Names.lean')] = (
            head(f'{NS}.«{pack}».Names', f'The named values of `{ks[0]}` and {len(ks) - 1} more, passed once for their '
                 'stores and\n  back-solved products (`Res.namePassB`).') +
            f'public import {NS}.«{pack}».DataC\npublic import LeanVM.Guest.CoreMode.Fam.NamePass\n' + cores +
            # a long body's checks pass the default heartbeats
            ('meta import LeanVM.KernelRfl\n' if cut else '') + '\nset_option maxRecDepth 100000\n' +
            ('set_option maxHeartbeats 0\n' if cut else '') +
            'set_option linter.all false\n\nnamespace LeanVM.Guest\n\n'
            'open LeanVM.Guest.CoreMode\n\n@[expose] public section\n\n' + ''.join(names_text(k, hints[k][1:]) for k in ks) +
            '\nend\n\nend LeanVM.Guest\n')
        def res_runs(k):
            """`k`'s residuals' check in runs, for a certificate of more than `RES_RUN` residuals: the runs' theorems
            and `Fn.«k».res_ok`, else nothing. From three runs on they read the atoms the residuals need as a value
            computed once (`Fn.«k».resAtoms`, a `kernel_lit`, which evaluates them twice)."""
            f, n, m = f'Fn.«{k}»', names[k], -(-len(R[k]['cert'].res) // RES_RUN)
            if m < 2:
                return ''
            lit, eq = (f'{f}.resAtoms', f'{f}.resAtoms_eq') if m > 2 else (f'(resAtoms {f}.core (hcertOf {n}))', 'rfl')
            return ((f'kernel_lit {lit} : List Core.Atom := resAtoms {f}.core (hcertOf {n})\n' if m > 2 else '') +
                    ''.join(f'theorem {f}.res_r{i} : resRunB {f}.core (hcertOf {n}) (xcOf {n}) {lit} '
                            f'{RES_RUN * i} {RES_RUN} = true := by decide +kernel\n' for i in range(m)) +
                    f'theorem {f}.res_ok : resOkF {f}.core (hcertOf {n}) (xcOf {n}) = true :=\n'
                    f'  resOkF_of_runs {eq} {RES_RUN} {m} (by decide +kernel) fun i hi ↦ match i, hi with\n' +
                    ''.join(f'    | {i}, _ => {f}.res_r{i}\n' for i in range(m)) +
                    f'    | _ + {m}, h => absurd h (by omega)\n')
        fam = ''.join(res_runs(k) +
                      f'theorem Fn.«{k}».famOk : EndExec.famB hcertOf (xcOf {names[k]}) (xpreOf {names[k]}, xpostOf {names[k]}) '
                      f'{names[k]} Fn.«{k}».core = true :=\n  EndExec.famB_of (EndExec.famRest_of ' +
                      (f'Fn.«{k}».res_ok' if res_runs(k) else DK) + f'{(" " + DK) * 5} {SEMK})' +
                      f'\n    (Res.namePassB_mulNz Fn.«{k}».names_ok (by decide +kernel))\n' for k in ks)
        files[os.path.join(GEN, pack, 'Fam.lean')] = (
            head(f'{NS}.«{pack}».Fam', f'The family checks of `{ks[0]}` and {len(ks) - 1} more (`EndExec.famB`).') +
            f'public import {NS}.Hc\npublic import LeanVM.Guest.CoreMode.FamK\n' +
            f'public import {NS}.«{pack}».Names\n' + cores +
            ('meta import LeanVM.Guest.KernelLit\n' if 'kernel_lit ' in fam else '') +
            # the longest bodies' checks pass the default heartbeats
            '\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\nset_option linter.all false\n\n'
            'namespace LeanVM.Guest\n\nopen LeanVM.Guest.CoreMode\n\n@[expose] public section\n\n' + fam + '\nend\n\nend LeanVM.Guest\n')

    def xr(k, which):
        return '[]' if xrun_lits(k, R) is None else f'CoreMode.HcSig.«{k}».{which}'

    def entT(k):
        return f'⟨Fn.«{k}».hcert, Fn.«{k}».pows, Fn.«{k}».csigs, {xr(k, "xpre")}, {xr(k, "xpost")}⟩'
    ent = trie({names[k]: entT(k) for k in R})
    eqs = ''.join(f'theorem Fn.«{k}».ent_eq : CoreMode.hcEnt {names[k]} = {entT(k)} :=\n  HeapAll.idLook_eq (by kernel_rfl)\n'
                  for k in sorted(R))
    files[os.path.join(GEN, 'Hc.lean')] = (
        head(f'{NS}.Hc', 'Every function\'s heap certificate, powers of `g` and view of its callees, by index.') +
        'public import LeanVM.Guest.CoreMode.HeapAll\n'
        'public import LeanVM.Guest.CoreMode.Gen.FnData\n' +
        ''.join(f'public import {NS}.«{p}».DataC\n' for p in sorted(packs)) +
        'meta import LeanVM.KernelRfl\n' +
        ''.join(f'public import {m}\n' for m in sorted({genfiles.pack_module('CoreMode.Pows', home[k]) for k in R})) +
        '\nset_option maxRecDepth 100000\nset_option linter.all false\n\nnamespace LeanVM.Guest.CoreMode\n\n'
        'open LeanVM.Guest.Exec (PowTree)\n\n@[expose] public section\n\n'
        '/-- Every function\'s entry, keyed by its index (`FnId`). -/\n'
        f'noncomputable def hcEntT : Core.Trie HeapAll.HcEnt :=\n  {ent}\n\n'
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
        '/-- The runs of a function\'s preconditions its semantic contract writes at its entry, left out of its callers\' '
        'view (`HeapModed.SemD.xpre`). -/\n'
        'noncomputable def xpreOf (f : FnId) : List CRun := (hcEnt f).xpre\n\n'
        '/-- The runs its semantic contract writes at its return, added to its callers\' view (`HeapModed.SemD.xpost`). -/\n'
        'noncomputable def xpostOf (f : FnId) : List CRun := (hcEnt f).xpost\n\n'
        '/-- **The guest\'s semantic data** (`EndExec.semDOf`): the registry\'s contracts and ghost words that are values '
        'of a body, the exempt runs. -/\n'
        'noncomputable def semD : HeapModed.SemD :=\n'
        '  ⟨fun f ↦ FnReg.sems.lookup f, xpreOf, xpostOf, fun f ↦ FnReg.vgLoops.lookup f⟩\n\n'
        '/-- **A caller\'s view of a function with no exempt run** is its signature, from its entry. -/\n'
        'theorem view_nil {g : FnId} {H : HCert} {P : PowTree} {C : List (FnId × HSig)} (h : hcEnt g = ⟨H, P, C, [], []⟩) :\n'
        '    HeapModed.viewOf hcertOf semD g = H.sig :=\n'
        '  HeapModed.viewOf_nil (congrArg HeapAll.HcEnt.hcert h) (congrArg HeapAll.HcEnt.xpre h) '
        '(congrArg HeapAll.HcEnt.xpost h)\n\n'
        '/-- **A caller\'s view of a function** at its exempt runs, from its entry. -/\n'
        'theorem view_eq {g : FnId} {H : HCert} {P : PowTree} {C : List (FnId × HSig)} {a b : List CRun}\n'
        '    (h : hcEnt g = ⟨H, P, C, a, b⟩) : HeapModed.viewOf hcertOf semD g = HeapModed.viewS H.sig a b :=\n'
        '  HeapModed.viewOf_eq (congrArg HeapAll.HcEnt.hcert h) (congrArg HeapAll.HcEnt.xpre h) '
        '(congrArg HeapAll.HcEnt.xpost h)\n\n'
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
            glob.glob(os.path.join(GEN, '*', 'FamR*.lean')) + glob.glob(os.path.join(GEN, '*', 'Names.lean')) +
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
    fam += mem('fam', 'EndExec.famB hcertOf (xcOf fn.id) (xpreOf fn.id, xpostOf fn.id) fn.id fn = true',
               'famOk')
    fam.append(
        '/-- **Every function\'s family checks** (`EndExec.famB`). -/\n'
        'theorem famOk_all : ∀ f fn, coreProgram.find? f = some fn →\n'
        '    EndExec.famB hcertOf (xcOf f) (xpreOf f, xpostOf f) f fn = true :=\n'
        '  HeapAll.found_of_all (Q := fun f fn ↦ EndExec.famB hcertOf (xcOf f) (xpreOf f, xpostOf f) f fn = true)\n'
        '    famMem\n\n'
        '/-- **The honest tree is moded** (`EndExec.moded_of_ref` at the guest\'s certificates). -/\n'
        'theorem moded_ref {r : EndExec.PRef} (hr : r.Ok) : r.T.Moded coreProgram :=\n'
        '  EndExec.moded_of_ref (xpreOf := xpreOf) (xpostOf := xpostOf) hr certOk_all famOk_all main_gw main_pre\n'
        '    main_preR main_preP main_prePR\n\n'
        'end\n\nend LeanVM.Guest.CoreMode\n\n' + guards('famOk_all', 'moded_ref'))
    return {os.path.join(GEN, 'CertAll.lean'): ''.join(cert), os.path.join(GEN, 'All.lean'): ''.join(fam)}
