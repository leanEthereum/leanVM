"""The Lean modules of `heapall.py`'s certificates (`heapall.py --emit [--check]`): every function's certificate
checked as `CoreMode/HeapModed.lean`'s `CertOk` asks, and the guest's lookups by name.

Per pack (the pack holding the function's core, `coreir.pack_of`), in `CoreMode/Gen/<pack>/`:

* `Sig.lean`: each function's own heap signature `CoreMode.HcSig.«f».sig`;
* `DataC.lean`: each function's certificate `Fn.«f».hcert` and its view of its callees `Fn.«f».csigs`, each entry its
  callee's own signature (`heapall.py`'s round 2: a caller's view is the callee's own signature);
* `Ok<j>.lean`: `Fn.«f».localOk : HeapAll.LocalOk ..` (`CoreMode/HeapAll.lean`): its heap check `HeapCSpec` from its lean
  items (`heaploc.py`'s `Fn.«f».heap_okL`, `GenHL/`), or, for a function they do not cover (`heaploc.HEAPC` and the
  ones `heaploc.collect` reports), `heapOkC` in one kernel evaluation, by its windows (`GenW/<f>/`, `GenWL/<f>/` for a
  loop helper, `heapwin.py`), or, for a certificate split at a selector, `heapOkC_split` with each arm in one
  evaluation or by its windows (`GenW/<f>/A<r>/`); no ghost value, its stores, hints, frame run cells and callees
  listed, one evaluation each;
* `Cert.lean`: `Fn.«f».certOk : HeapModed.CertOk (powsOf n) hcertOf (csigsOf n) n Fn.«f».core` (`n` its index);
* `Fam.lean`: `Fn.«f».famOk : EndExec.famB hcertOf (xcOf n) (mzOf n) n Fn.«f».core = true`: one kernel evaluation, or,
  for a body `mulnz.py` cuts into runs, `EndExec.famB_of` over its checks one evaluation each, its back-solved
  products' check `Res.namedC Res.mulChk` by its runs (`Fn.«f».mz` in `DataC.lean`, each run's evaluation in
  `FamR<j>.lean`, which also holds the runs of its stores' check, `Ok<j>.lean`'s).

`Gen/Hc.lean`: `CoreMode.hcertOf`, `powsOf`, `csigsOf`, `xcOf`, `mzOf` (a trie keyed by the function's index,
`HeapAll.look`), each function's `ent_eq`/`hc_eq`. The lean items' modules (`GenHL/`) are written with these
(`heaploc.files_of`). `Gen/CertAll.lean`: `CoreMode.certOk_all` over
`coreProgram`, `main`'s signature facts. `Gen/All.lean`: `CoreMode.famOk_all` and `moded_ref` (`EndExec.moded_of_ref`
applied).
"""
import os, sys, re, glob, collections, functools
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.path.append(os.path.join(HERE, '..'))
import genfiles  # noqa: E402
import infer as I  # noqa: E402
sys.modules.setdefault('infer', I)
import callc  # noqa: E402
import coreir  # noqa: E402

GUEST = callc.GUEST
GEN = os.path.join(GUEST, 'CoreMode', 'Gen')
GENW = os.path.join(GUEST, 'CoreMode', 'GenW')
GENWL = os.path.join(GUEST, 'CoreMode', 'GenWL')
head = genfiles.header('core-mode/heapall.py --emit')
NS = 'LeanVM.Guest.CoreMode.Gen'
DK = '(by decide +kernel)'
# the estimated kernel work (thousands of heartbeats, `heapwin.fn_cost`) of the one-piece heap checks one `Ok` module
# holds at most, and its functions at most
OK_COST, OK_FNS = 200000, 40
# the functions of one chunk of `certOk_all`'s and `famOk_all`'s lists
CHUNK = 100
# the atoms of a heavy function's back-solved products' runs (`mulnz.py`) one `FamR<j>` module checks at most
FAMR_ATOMS = 12000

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


def fid(k):
    """The index `Fn.«k».core.id` holds (`FnId`), as its pack's core module states it."""
    return FIDS()[k]


@functools.cache
def FIDS():
    """`fid` of every function, by key."""
    from compiled import BD
    out = {}
    for k, bs in BD.core_blocks().items():
        m = next(m for _, _, text in bs for m in [re.search(r'\bid := (\d+)', text)] if m)
        out[k] = int(m.group(1))
    return out


def sig_file(pack, ks, R):
    """`Gen/<pack>/Sig.lean`: the own heap signatures of the pack's functions `ks`, each with its auxiliary
    declarations."""
    EM = callc._em()
    out = [head(f'{NS}.«{pack}».Sig', "The own heap signatures of the pack's functions (`«f».sig`).") + SIG_HEADER]
    for k in sorted(ks):
        ax = EM.Aux()
        t = EM.lsig(R[k]['cert'].sig, ax)
        out += [d.replace('def ', f'def «{k}».', 1) for d in ax.defs] + [f'def «{k}».sig : CoreMode.HSig := {t}\n']
    out.append('\nend\nend LeanVM.Guest.CoreMode.HcSig\n')
    return ''.join(out)


def ldata(k, r, own):
    """A function's certificate (its signature its own, `Sig.lean`'s) and its view of its callees, each entry its
    callee's own signature, as Lean: `(text, callees)`."""
    EM = callc._em()
    aux, body = EM.lcert(r['cert'], data=True)
    aux = [d for d in aux if not d.startswith('def sig_')]
    assert body.startswith('  sig := ')
    body = f'  sig := {sig_ref(k)}' + body[body.index('\n  reads := '):]
    used = {k}
    cs = []
    for f, h in sorted(r['cs'].items()):
        c = I.callee(f)
        if c not in own or callc.lcsigK(h) != own[c]:
            raise SystemExit(f'heapall --emit: {k}\'s view of {f} is not its own signature')
        used.add(c)
        cs.append(f'({fid(c)}, {sig_ref(c)})')
    cst = ',\n    '.join(cs)
    sep = ' ' if len(cst) < 60 and '\n' not in cst else '\n  '
    return (''.join(f'{d}\n' for d in aux) + f'def hcert : CoreMode.HCert where\n{body}\n'
            f'def csigs : List (FnId × CoreMode.HSig) :={sep}[{cst}]\n'), used


def read_fn(k):
    """The loads a function's certificate designates reads (`Res.storeChk`'s `isRead`)."""
    return f'(fun d p off ↦ (Fn.«{k}».hcert.readWit d p off).isSome)'


def mz_parts(k, n, rs, res):
    """A function's passes over named values by its runs `rs` (`mulnz.runs`, `Res.namedC`): its `DataC` part (the
    values each run but the last states, `Fn.«k».mzN<i>`, `mzK<i>`, the runs `Fn.«k».mz` and, without nonzero values,
    `Fn.«k».mzS`), its runs' theorems (`Fn.«k».mzRun<i>` of the back-solved products' check, `Fn.«k».stRun<i>` of the
    stores', one kernel evaluation each) in groups of at most `FAMR_ATOMS` atoms, its `Fam.lean` part (the other
    checks one evaluation each, `Fn.«k».mulOk` by the chain of runs, `famOk` by `EndExec.famB_of`) and its stores'
    check (`HeapAll.LocalOk.stores`) by the chain of runs."""
    import mulnz
    from compiled import BD
    body = BD.core_fn(BD.core_texts()[k])[1]
    f = f'Fn.«{k}»'

    def vs(r):
        return 'Res.vsOf [%s]' % ', '.join('(%d, %d)' % p for p in r)
    data = ''.join(f'def mzN{i + 1} : List LeanVM.Core.V := {vs(N)}\ndef mzK{i + 1} : List LeanVM.Core.V := {vs(K)}\n'
                   for i, (_, N, K) in enumerate(rs))
    data += ('def mz : List (ℕ × List LeanVM.Core.V × List LeanVM.Core.V) := [' +
             ', '.join(f'({m}, mzN{i + 1}, mzK{i + 1})' for i, (m, _, _) in enumerate(rs)) + ']\n')
    data += ('def mzS : List (ℕ × List LeanVM.Core.V × List LeanVM.Core.V) := [' +
             ', '.join(f'({m}, mzN{i + 1}, [])' for i, (m, _, _) in enumerate(rs)) + ']\n')
    offs = [0]
    for m, _, _ in rs:
        offs.append(offs[-1] + m)
    st = [(f'{f}.core.params', f'(EndExec.nzOf {n})')] + \
        [(f'{f}.mzN{i}', f'{f}.mzK{i}') for i in range(1, len(rs) + 1)]
    store = f'(Res.storeChk {read_fn(k)})'
    groups, cur, c = [], [], 0
    for i, o in enumerate(offs):
        last = i == len(rs)
        seg = f'({f}.core.body.drop {o})' if last else f'(({f}.core.body.drop {o}).take {rs[i][0]})'
        nxt = ('[]', '[]') if last else st[i + 1]
        x = mulnz.atoms(body[o:] if last else body[o:o + rs[i][0]])
        if cur and c + x > FAMR_ATOMS:
            groups.append(cur)
            cur, c = [], 0
        cur.append(f'theorem {f}.mzRun{i} : Res.runB Res.mulChk {st[i][0]} {st[i][1]} {seg} {nxt[0]} {nxt[1]} = true '
                   f':=\n  by decide +kernel\n'
                   f'theorem {f}.stRun{i} : Res.runB {store} {st[i][0]} [] {seg} {nxt[0]} [] = true :=\n'
                   '  by decide +kernel\n')
        c += x
    groups.append(cur)

    def chain(run):
        out = f'(Res.chainB_nil {f}.{run}{len(rs)})'
        for i in reversed(range(len(rs))):
            out = f'(Res.chainB_cons {f}.{run}{i}\n    {out})'
        return out
    fam = fam_text(k, n, res, f' by\n  rw [{f}.mz_eq]\n  exact {chain("mzRun")}')
    return data, groups, fam, f'⟨{f}.mzS, {chain("stRun")}⟩'


def fam_text(k, n, res, mul=' ' + DK):
    """`Fn.«k».famOk` by `EndExec.famB_of`, each of its checks one kernel evaluation (the conjunction in one evaluation
    costs several times their sum on a large body), its residuals with the body's range checks and constants in tries,
    each at its hint (`CoreMode.resOk_of_THK`, `reshint.py`), the back-solved products' check by `mul`."""
    import reshint
    f = f'Fn.«{k}»'
    hs = reshint.hints_text(reshint.hint(k, r) for r in res)
    return (f'theorem {f}.famRes : resOk ⟨{f}.core, hcertOf {n}, xcOf {n}, []⟩ = true :=\n'
            f'  CoreMode.resOk_of_THK (S := {hex(reshint.rc_bits(k, res))}) (hs := {hs}) {DK}\n'
            f'theorem {f}.famXc : EndExec.xcB {n} {f}.core.params.length (xcOf {n}) = true := {DK}\n'
            f'theorem {f}.famPar : paramsN {f}.core.params 0 = true := {DK}\n'
            f'theorem {f}.famKind : EndExec.kindB (hcertOf {n}) {n} {f}.core = true := {DK}\n'
            f'theorem {f}.famTerm : EndExec.termB (hcertOf {n}) {f}.core = true := {DK}\n'
            f'theorem {f}.famLink : EndExec.linkB hcertOf {n} {f}.core = true := {DK}\n'
            f'theorem {f}.mulOk : Res.namedC Res.mulChk (EndExec.nzOf {n}) {f}.core (mzOf {n}) = true :={mul}\n'
            f'theorem {f}.famOk : EndExec.famB hcertOf (xcOf {n}) (mzOf {n}) {n} {f}.core = true :=\n'
            f'  EndExec.famB_of {f}.famRes {f}.famXc {f}.famPar {f}.famKind {f}.famTerm {f}.mulOk {f}.famLink\n')


def data_lit(t):
    """The list literals of a data module built as terms (`data%`, `Guest/DataLit.lean`)."""
    return re.sub(r'(:=\n  |\n  [a-z][A-Za-z0-9]* := )\[', r'\1data% [', t)


def sig_of(k, r):
    """The callees' signatures as the check reads them, its own included (`HeapAll.sigL_cons_eq`)."""
    import heapwin
    sigs = {I.callee(f): h for f, h in r['cs'].items()}
    sigs[k] = r['cert'].sig
    return lambda g: sigs.get(I.callee(g), heapwin.C.EMPTY)


def costs(R, hl):
    """Each function's estimated one-piece heap check (`heapwin.fn_cost`): `{k: cost}`, a split certificate's
    `{k: [arm costs]}`; `0` for one its lean items check (`hl`)."""
    import heapwin
    out = {}
    for k in sorted(R):
        if k in hl:
            out[k] = 0
            continue
        H, sigOf = R[k]['cert'], sig_of(k, R[k])
        if getattr(H, 'arms', None):
            out[k] = []
            for r in range(len(H.arms)):
                with I.at_arm(k, (H.sel, r)):
                    out[k].append(heapwin.fn_cost(k, callc.arm_cert(H, r), sigOf))
        else:
            out[k] = heapwin.fn_cost(k, H, sigOf)
    return out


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


def windows(R, po, cost, hl):
    """The heap checks estimated past `heapwin.BUDGET`, in windows (`heapwin.one`): `GenW/<f>/` (`GenW/<f>/A<r>/` an
    arm's, `GenWL/<f>/` a loop helper's), its `Ok.lean` stating `Fn.«f».heap_okW` (`Fn.«f».Arm<r>.heap_okW`) at the
    signatures as `CFun.sigOf` reads them. `(files, {k: module} | {k: {r: module}})`."""
    import heapwin
    files, mods = {}, {}
    for k in sorted(R):
        if k in hl:
            continue
        H, sigOf = R[k]['cert'], sig_of(k, R[k])
        pre = sig_ref(k)[:-len('sig')] + 'sig_pre'
        data = f'{NS}.«{po[k][0]}».DataC'
        if getattr(H, 'arms', None):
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
                    mods.setdefault(k, {})[r] = base + '.Ok'
            continue
        if cost[k] <= heapwin.BUDGET:
            continue
        loop = k in I.IS_LOOP
        root = 'LeanVM.Guest.CoreMode.' + ('GenWL' if loop else 'GenW')
        gen = dict(root=root, sub='HeapWL' if loop else 'HeapWG', final='heap_okW', pre=pre, data=[data],
                   names=sorted(R[k]['cs']))
        for name, text in heapwin.one(k, H, sigOf, po, gen):
            files[os.path.join(GENWL if loop else GENW, k, name + '.lean')] = text
        mods[k] = f'{root}.«{k}».Ok'
    return files, mods


# a function's lean heap check in its `GenHL` module: its name, its check (`okBody`, `okLoop`, `okDisp`, `okSplit`,
# `okSel`)
HL_RE = re.compile(r'^namespace LeanVM\.Guest\.Fn\.«([^»]+)»$(?:(?!^end ).)*?^theorem heap_okL : HLoc\.(\w+) ',
                   re.M | re.S)


def hl_index(files):
    """Each function the lean items check (`heaploc.files_of`'s modules `files`): `{k: (module, check)}`."""
    out = {}
    for path, text in files.items():
        mod = 'LeanVM.' + os.path.relpath(path, os.path.dirname(GUEST))[:-len('.lean')].replace(os.sep, '.')
        mod = '.'.join(f'«{p}»' if not re.fullmatch(r'[A-Za-z_][A-Za-z0-9_]*', p) else p for p in mod.split('.'))
        for m in HL_RE.finditer(text):
            out[m.group(1)] = (mod, m.group(2))
    return out


def heap_proof(k, H, wins, hl):
    """`Fn.«k».heap_ok`'s proof: its lean items' check (`hl[k]`, `HLoc.okBody_spec` and the others), else `heapOkC` in
    one kernel evaluation, its windows', or a split's shared checks and each arm's (`CoreMode.heapOkC_spec`)."""
    if k in hl:
        return f'HeapAll.heap_of_sigW (CoreMode.HLoc.{hl[k][1]}_spec Fn.«{k}».heap_okL)'
    if getattr(H, 'arms', None):
        arms = 'CoreMode.selArmsOk_nil'
        for r in reversed(range(len(H.arms))):
            prf = f'Fn.«{k}».Arm{r}.heap_okW' if r in wins.get(k, {}) else DK
            arms = f'(CoreMode.selArmsOk_cons {prf}\n    {arms})'
        return f'HeapAll.heap_of_sigW (CoreMode.heapOkC_spec (CoreMode.heapOkC_split {DK}\n    {arms}))'
    if k in wins:
        return f'HeapAll.heap_of_sigW (CoreMode.heapOkC_spec Fn.«{k}».heap_okW)'
    return f'HeapAll.heap_of_sigW (CoreMode.heapOkC_spec {DK})'


def ok_text(k):
    """`Fn.«k».localOk` and its parts."""
    f = f'Fn.«{k}»'
    return (f'theorem {f}.heap_ok : CoreMode.HeapCSpec {f}.pows (HeapModed.sigL (({f}.core.id, {f}.hcert.sig) :: '
            f'{f}.csigs)) {f}.core {f}.hcert :=\n  {{prf}}\n'
            f'theorem {f}.noGhost_ok : CoreMode.noGhost {f}.core = true := by\n'
            f'  rw [← LeanVM.Guest.CoreMode.HLoc.noGhostF_eq rfl]; decide +kernel\n'
            f'theorem {f}.called_ok : HeapModed.calledInB (({f}.core.id, {f}.hcert.sig) :: {f}.csigs) {f}.core.body = '
            f'true := by\n  rw [HeapAll.calledInB_eq]; decide +kernel\n'
            f'theorem {f}.stores_ok : ∃ runs, Res.namedC (Res.storeChk {read_fn(k)}) [] {f}.core runs = true :=\n'
            f'  {{stores}}\n'
            f'theorem {f}.hints_ok : HeapModed.hintsLenB {f}.core = true := by\n'
            f'  rw [HeapAll.hintsLenB_eq]; decide +kernel\n'
            f'theorem {f}.fasIn_ok : HeapModed.fasInRunB {f}.hcert {f}.core = true := by decide +kernel\n'
            f'theorem {f}.localOk : HeapAll.LocalOk {f}.pows {f}.hcert {f}.csigs {f}.core :=\n'
            f'  ⟨{f}.heap_ok, {f}.noGhost_ok, {f}.called_ok, Exec.PowTree.ok_of_okW {f}.pows_ok, {f}.stores_ok, '
            f'{f}.hints_ok, {f}.fasIn_ok, rfl⟩\n\n')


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


def emit(R, check):
    po = coreir.pack_of()
    import compiled
    home = compiled.fn_pows()[1]
    order = core_order()
    if sorted(order) != sorted(R):
        raise SystemExit('heapall --emit: the certificates are not the core functions\'s (missing: %s)' %
                         sorted(set(order) - set(R))[:8])
    names = {k: fid(k) for k in R}
    own = {k: callc.self_sig(r) for k, r in R.items()}
    packs = collections.defaultdict(list)
    for k in sorted(R):
        packs[po[k][0]].append(k)
    files = {}
    import heaploc
    fns, why = heaploc.collect()
    hlfiles = heaploc.files_of(fns)
    hl = hl_index(hlfiles)
    files.update(hlfiles)
    cost = costs(R, hl)
    wfiles, wins = windows(R, po, cost, hl)
    files.update(wfiles)
    import mulnz
    mzs = {k: mz_parts(k, names[k], rs, R[k]['cert'].res) for k in sorted(R) for rs in [mulnz.runs(k)] if rs}
    for pack, ks in sorted(packs.items()):
        files[os.path.join(GEN, pack, 'Sig.lean')] = sig_file(pack, ks, R)
        out, used = [], set()
        for k in ks:
            t, u = ldata(k, R[k], own)
            used |= u
            t += mzs[k][0] if k in mzs else ''
            out.append(f'\nnamespace LeanVM.Guest.Fn.«{k}»\n@[expose] public section\n{t}\nend\nend LeanVM.Guest.Fn.«{k}»\n')
        imps = ''.join(f'public import {NS}.«{q}».Sig\n' for q in sorted({po[c][0] for c in used}))
        if any(k in mzs for k in ks):
            imps += 'public import LeanVM.Guest.CoreMode.Fam.Named\n'
        files[os.path.join(GEN, pack, 'DataC.lean')] = data_lit(
            head(f'{NS}.«{pack}».DataC', f'The heap certificates of `{ks[0]}` and {len(ks) - 1} more, their views of '
                 f'their callees\' heap signatures.') + DATA_HEADER + imps +
            '\nset_option maxRecDepth 100000\nset_option linter.all false\n' + ''.join(out))
        rmods, rof = [], collections.defaultdict(list)
        for k in ks:
            for th in (mzs[k][1] if k in mzs else []):
                mod = f'{NS}.«{pack}».FamR{len(rmods)}'
                rmods.append(mod)
                rof[k].append(mod)
                files[os.path.join(GEN, pack, f'FamR{len(rmods) - 1}.lean')] = (
                    head(mod, f'Runs of `{k}`\'s passes over named values (`Res.runB`).') +
                    f'public import {NS}.«{pack}».DataC\npublic import LeanVM.Guest.EndExecCoreNode\n'
                    f'public import LeanVM.Guest.Pack.«{po[k][0]}».{po[k][1]}\n'
                    '\nset_option maxRecDepth 100000\nset_option linter.all false\n\nnamespace LeanVM.Guest\n\n'
                    'open LeanVM.Guest.CoreMode\n\n@[expose] public section\n\n' + ''.join(th) +
                    '\nend\n\nend LeanVM.Guest\n')
        oks = []
        for j, g in enumerate(groups(ks, cost)):
            mod = f'{NS}.«{pack}».Ok{j}'
            oks.append(mod)
            wm = sorted({x for k in g for x in ([wins[k]] if isinstance(wins.get(k), str) else
                                                 list(wins.get(k, {}).values()))})
            imps = (f'public import LeanVM.Guest.CoreMode.HeapAll\npublic import LeanVM.Guest.CoreMode.HeapLocLoop\n'
                    'public import LeanVM.Guest.CoreMode.HeapLocPre\n'
                    f'public import {NS}.«{pack}».DataC\n' +
                    ''.join(f'public import LeanVM.Guest.Pack.«{q}».{c}\n' for q, c in sorted({po[k] for k in g})) +
                    ''.join(f'public import {m}\n' for m in sorted({genfiles.pack_module('CoreMode.Pows', home[k])
                                                                   for k in g})) +
                    ''.join(f'public import {w}\n' for w in wm) +
                    ''.join(f'public import {m}\n' for m in sorted({hl[k][0] for k in g if k in hl})) +
                    ''.join(f'public import {m}\n' for k in g for m in rof[k]))
            body = ''.join(ok_text(k).replace('{prf}', heap_proof(k, R[k]['cert'], wins, hl))
                           .replace('{stores}', mzs[k][3] if k in mzs else f'⟨[], {DK}⟩') for k in g)
            files[os.path.join(GEN, pack, f'Ok{j}.lean')] = (
                head(mod, f'The own checks of `{g[0]}` and {len(g) - 1} more (`HeapAll.LocalOk`).') + imps +
                '\nset_option maxRecDepth 100000\nset_option linter.all false\n\nnamespace LeanVM.Guest\n\n'
                'open LeanVM.Guest.CoreMode\n\n@[expose] public section\n\n' + body + 'end\n\nend LeanVM.Guest\n')
        cert = []
        for k in ks:
            f = f'Fn.«{k}»'
            ag = 'HeapAll.agree_nil'
            for c in reversed(sorted(R[k]['cs'])):
                ag = f'(HeapAll.agree_cons (congrArg HCert.sig Fn.«{I.callee(c)}».hc_eq)\n    {ag})'
            cert.append(f'theorem {f}.certOk : HeapModed.CertOk (powsOf {names[k]}) hcertOf (csigsOf {names[k]}) '
                        f'{names[k]} {f}.core :=\n  HeapAll.certOk_of_local {f}.hc_eq (congrArg HeapAll.HcEnt.pows '
                        f'{f}.ent_eq)\n    (congrArg HeapAll.HcEnt.csigs {f}.ent_eq) rfl {f}.localOk\n    {ag}\n\n')
        files[os.path.join(GEN, pack, 'Cert.lean')] = (
            head(f'{NS}.«{pack}».Cert', f'The heap certificates of `{ks[0]}` and {len(ks) - 1} more checked '
                 '(`HeapModed.CertOk`).') + f'public import {NS}.Hc\n' + ''.join(f'public import {o}\n' for o in oks) +
            '\nset_option maxRecDepth 100000\nset_option linter.all false\n\nnamespace LeanVM.Guest\n\n'
            'open LeanVM.Guest.CoreMode\n\n@[expose] public section\n\n' + ''.join(cert) + 'end\n\nend LeanVM.Guest\n')
        fam = ''.join(mzs[k][2] if k in mzs else fam_text(k, names[k], R[k]['cert'].res) for k in ks)
        files[os.path.join(GEN, pack, 'Fam.lean')] = (
            head(f'{NS}.«{pack}».Fam', f'The family checks of `{ks[0]}` and {len(ks) - 1} more (`EndExec.famB`).') +
            f'public import {NS}.Hc\npublic import LeanVM.Guest.EndExecCoreNode\n'
            'public import LeanVM.Guest.CoreMode.ResTab\n' +
            ''.join(f'public import LeanVM.Guest.Pack.«{q}».{c}\n' for q, c in sorted({po[k] for k in ks})) +
            ''.join(f'public import {r}\n' for r in rmods) +
            '\nset_option maxRecDepth 100000\nset_option linter.all false\n\nnamespace LeanVM.Guest\n\n'
            'open LeanVM.Guest.CoreMode\n\n@[expose] public section\n\n' + fam + '\nend\n\nend LeanVM.Guest\n')

    def mz(k):
        return f'Fn.«{k}».mz' if k in mzs else '[]'
    ent = trie({names[k]: f'⟨Fn.«{k}».hcert, Fn.«{k}».pows, Fn.«{k}».csigs, {mz(k)}⟩' for k in R})
    eqs = ''.join(f'theorem Fn.«{k}».ent_eq : CoreMode.hcEnt {names[k]} = ⟨Fn.«{k}».hcert, Fn.«{k}».pows, '
                  f'Fn.«{k}».csigs, {mz(k)}⟩ :=\n  HeapAll.look_eq rfl\n'
                  f'theorem Fn.«{k}».hc_eq : CoreMode.hcertOf {names[k]} = Fn.«{k}».hcert := '
                  f'congrArg HeapAll.HcEnt.hcert Fn.«{k}».ent_eq\n' +
                  (f'theorem Fn.«{k}».mz_eq : CoreMode.mzOf {names[k]} = Fn.«{k}».mz := '
                   f'congrArg HeapAll.HcEnt.mz Fn.«{k}».ent_eq\n' if k in mzs else '') for k in sorted(R))
    files[os.path.join(GEN, 'Hc.lean')] = (
        head(f'{NS}.Hc', 'Every function\'s heap certificate, powers of `g` and view of its callees, by index.') +
        'public import LeanVM.Guest.CoreMode.HeapAll\n'
        'public import LeanVM.Guest.CoreMode.Gen.FnData\n' +
        ''.join(f'public import {NS}.«{p}».DataC\n' for p in sorted(packs)) +
        ''.join(f'public import {m}\n' for m in sorted({genfiles.pack_module('CoreMode.Pows', home[k]) for k in R})) +
        '\nset_option maxRecDepth 100000\nset_option linter.all false\n\nnamespace LeanVM.Guest.CoreMode\n\n'
        'open LeanVM.Guest.Exec (Trie PowTree)\n\n@[expose] public section\n\n'
        '/-- Every function\'s entry, keyed by its index. -/\n'
        f'noncomputable def hcEntT : Trie HeapAll.HcEnt :=\n  {ent}\n\n'
        '/-- A function\'s entry. -/\nnoncomputable def hcEnt (f : FnId) : HeapAll.HcEnt := '
        'HeapAll.look hcEntT default f\n\n'
        '/-- **A function\'s heap certificate.** -/\nnoncomputable def hcertOf (f : FnId) : HCert := (hcEnt f).hcert\n\n'
        '/-- A function\'s powers of `g`. -/\nnoncomputable def powsOf (f : FnId) : PowTree := (hcEnt f).pows\n\n'
        '/-- A function\'s view of its callees\' signatures, its own first. -/\n'
        'noncomputable def csigsOf (f : FnId) : List (FnId × HSig) := (f, (hcertOf f).sig) :: (hcEnt f).csigs\n\n'
        '/-- A function\'s frame cells holding parameters whose exponent bounds below `2^62` every call site carries '
        '(`FnReg.expCarry`, `EndExec.xcB`). -/\n'
        'noncomputable def xcOf (f : FnId) : List ℕ :=\n'
        '  (FnReg.expCarry.filter fun c ↦ c.1 == f && Nat.ble c.2.2.2 (2 ^ 62)).map fun c ↦ 2 + c.2.1\n\n'
        '/-- The runs a function\'s passes over named values are split into (`Res.namedC`). -/\n'
        'noncomputable def mzOf (f : FnId) : List (ℕ × List Core.V × List Core.V) := (hcEnt f).mz\n\n'
        'end\n\nend LeanVM.Guest.CoreMode\n\nnamespace LeanVM.Guest\n\n@[expose] public section\n\n' + eqs +
        '\nend\n\nend LeanVM.Guest\n')
    files.update(all_files(order, names, sorted(packs)))
    have = (glob.glob(os.path.join(GEN, '*', 'Sig.lean')) + glob.glob(os.path.join(GEN, '*', 'DataC.lean')) +
            glob.glob(os.path.join(GEN, '*', 'DataLC.lean')) + glob.glob(os.path.join(GEN, '*', 'Ok*.lean')) +
            glob.glob(os.path.join(GEN, '*', 'Cert.lean')) + glob.glob(os.path.join(GEN, '*', 'Fam.lean')) +
            glob.glob(os.path.join(GEN, '*', 'FamR*.lean')) +
            glob.glob(os.path.join(GEN, 'Hc.lean')) + glob.glob(os.path.join(GEN, 'CertAll.lean')) +
            glob.glob(os.path.join(GEN, 'All.lean')) +
            glob.glob(os.path.join(GENW, '**', '*.lean'), recursive=True) +
            glob.glob(os.path.join(heaploc.OUT, '**', '*.lean'), recursive=True) +
            glob.glob(os.path.join(GENWL, '**', '*.lean'), recursive=True))
    stale = genfiles.sync(files, have, check)
    print('heapall: %d functions, %d by lean items, %d by heapOkC (%d of HEAPC, %d not covered: %s), %d windowed, '
          '%d files, %d lines' % (
              len(R), len(hl), len(R) - len(hl), len(heaploc.HEAPC), len(why),
              ', '.join(f'{k} ({w})' for k, w in sorted(why.items())), len(wins), len(files),
              sum(t.count('\n') for t in files.values())) +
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
            ''.join(f'public import {NS}.«{p}».Cert\n' for p in packs) + 'public import LeanVM.Guest.Data.Core\n' + opn]
    for i, ch in enumerate(chunks):
        cert.append(f'/-- Functions {i * CHUNK} to {i * CHUNK + len(ch) - 1} of the core program. -/\n'
                    f'noncomputable def coreChunk{i} : List Core.Fn :=\n  [' +
                    ',\n    '.join(f'Fn.«{k}».core' for k in ch) + ']\n\n')
    app = f'coreChunk{len(chunks) - 1}'
    for i in reversed(range(len(chunks) - 1)):
        app = f'coreChunk{i} ++ ({app})'
    cert.append(f'theorem coreProgram_chunks : coreProgram = {app} := rfl\n\n')
    cert += mem('cert', 'HeapModed.CertOk (powsOf fn.id) hcertOf (csigsOf fn.id) fn.id fn', 'certOk')
    cert.append(
        '/-- **Every function\'s heap certificate checks** at its view of its callees, their own signatures. -/\n'
        'theorem certOk_all : ∀ f fn, coreProgram.find? f = some fn →\n'
        '    HeapModed.CertOk (powsOf f) hcertOf (csigsOf f) f fn :=\n'
        '  HeapAll.found_of_all (Q := fun f fn ↦ HeapModed.CertOk (powsOf f) hcertOf (csigsOf f) f fn) certMem\n\n'
        'theorem main_gw : (hcertOf 1).sig.gw = [] := by decide +kernel\n'
        '/-- `main` needs the public words `g^0`, `g^1` only (`EndExec.root_of_pub`). -/\n'
        'theorem main_pre : ∀ c ∈ (hcertOf 1).sig.pre, c.bases = [] ∧ c.off < 2 := by decide +kernel\n'
        'theorem main_preR : (hcertOf 1).sig.preR = [] := by decide +kernel\n'
        'theorem main_preP : (hcertOf 1).sig.preP = [] := by decide +kernel\n'
        'theorem main_prePR : (hcertOf 1).sig.prePR = [] := by decide +kernel\n\n'
        'end\n\nend LeanVM.Guest.CoreMode\n\n' + guards('certOk_all'))
    fam = [head(f'{NS}.All', 'Every function\'s family checks (`famOk_all`); the guest\'s tree moded (`moded_ref`).') +
           f'public import {NS}.CertAll\n' + ''.join(f'public import {NS}.«{p}».Fam\n' for p in packs) + opn]
    fam += mem('fam', 'EndExec.famB hcertOf (xcOf fn.id) (mzOf fn.id) fn.id fn = true', 'famOk')
    fam.append(
        '/-- **Every function\'s family checks** (`EndExec.famB`). -/\n'
        'theorem famOk_all : ∀ f fn, coreProgram.find? f = some fn →\n'
        '    EndExec.famB hcertOf (xcOf f) (mzOf f) f fn = true :=\n'
        '  HeapAll.found_of_all (Q := fun f fn ↦ EndExec.famB hcertOf (xcOf f) (mzOf f) f fn = true) famMem\n\n'
        '/-- **The honest tree is moded** (`EndExec.moded_of_ref` at the guest\'s certificates). -/\n'
        'theorem moded_ref {r : EndExec.Ref} (hr : r.Ok) : r.T.Moded coreProgram :=\n'
        '  EndExec.moded_of_ref hr certOk_all famOk_all main_gw main_pre main_preR main_preP main_prePR\n\n'
        'end\n\nend LeanVM.Guest.CoreMode\n\n' + guards('famOk_all', 'moded_ref'))
    return {os.path.join(GEN, 'CertAll.lean'): ''.join(cert), os.path.join(GEN, 'All.lean'): ''.join(fam)}
