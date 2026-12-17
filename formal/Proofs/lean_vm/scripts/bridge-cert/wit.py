"""The witness hints' data check of every compiled function (`LeanVM/Guest/Bridge/WitChk/*.lean`).

Per window's module of alignment checks `align.py` writes, its function's `Bridge.witChk` over its alignment
context, with its computed hints' and jump cells' checks in one walk, by `decide +kernel`; the other functions' in
`alloc.py`'s modules. Per link module of `Guest/Checked`, each function's `Bridge.WitJ` (`Bridge.witJ_of`, reusing
the `Checked` and `ProgAl` link equations; a function checked whole, from `alloc.py`'s `bok`); and the assembly over
every function (`WitChk/All.lean`). `checks.py` writes them, a link module's checks in one module with the other
checks' (`Bridge/Chk/`).
"""
import os, re, sys, glob
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
sys.path.append(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
import genfiles  # noqa: E402
import data
import progal
import pair

BR = os.path.join(data.ROOT, 'Bridge')
OUT = os.path.join(BR, 'WitChk')
HEAD = genfiles.header('bridge-cert/wit.py')


def check_module(ctx_mod):
    """The module of checks for the functions whose context `ctx_mod` holds."""
    return pair.check_module(ctx_mod).replace('.PairChk.', '.WitChk.')


def gen():
    """The files, and the paths this check owns on disk."""
    ctxs, lk = progal.contexts(), progal.links()
    n = max(lk) + 1
    files = {}
    by_mod = {}
    for j, (k, _, _) in sorted(lk.items()):
        by_mod.setdefault(ctxs[k][2], []).append(k)
    for cm, ks in sorted(by_mod.items()):
        if not pair.windowed(cm):
            continue
        mod = check_module(cm)
        jc = lambda k: (f'Bridge.jcDataD plumb fs (cert.withPows Data.powTree) {ctxs[k][0]} core code.code '
                        f'(Fn.«{k}».idx == 1) = true')
        wp = lambda k: f'Bridge.witChk alignCtx fs core.body = true ∧ Bridge.pairChk {ctxs[k][0]} cert.locs fs core.body = true'
        if pair.sliced(cm):
            # the witness and computed hints' checks and the jump cells' in one walk, over the context with its cells
            # packed ahead (`Bridge.witPairJc_of_eq`); `pair.py`'s and `jumpcells.py`'s links read `pairOk`, `jcOk`
            # here
            body = data.fn_thms([t for k in ks for t in (
                (k, 'witPairOk', f'{wp(k)} ∧ {jc(k)}', 'rw [alignCtxEq]\nexact Bridge.witPairJc_of_eq (fn := core) '
                 '(code := code.code) alignCtxEq rfl (by decide +kernel)'),
                (k, 'witOk', 'Bridge.witChk alignCtx fs core.body = true', f':= Fn.«{k}».witPairOk.1'),
                (k, 'pairOk', f'Bridge.pairChk {ctxs[k][0]} cert.locs fs core.body = true', f':= Fn.«{k}».witPairOk.2.1'),
                (k, 'jcOk', jc(k), f':= Fn.«{k}».witPairOk.2.2'))])
        else:
            # the witness hints' check and the computed hints' each by its own walk, the jump cells' apart (`alloc.py`)
            body = data.fn_thms([t for k in ks for t in (
                (k, 'witOk', 'Bridge.witChk alignCtx fs core.body = true', 'rw [Bridge.witChk_eq_K]\ndecide +kernel'),
                (k, 'pairOk', f'Bridge.pairChk {ctxs[k][0]} cert.locs fs core.body = true',
                 'apply Bridge.pairChk_of_fast\ndecide +kernel'))])
        files[os.path.join(OUT, mod.split('WitChk.')[1].strip('«»') + '.lean')] = (
            HEAD(mod=mod, what="The kernel's checks that compiled functions' witness and computed hints pass the data checks.")
            + 'public import LeanVM.Guest.Bridge.FnChk\n' + f'public import {cm}\n'
            + ''.join(f'public import {m}\n' for m in pair.pack_imports(cm))
            + '\n' + body.rstrip('\n') + '\n')
    groups = {}
    for j in sorted(lk):
        groups.setdefault(lk[j][1], []).append(j)
    fss = set()
    for p in glob.glob(os.path.join(data.ROOT, 'Checked', 'Link*.lean')):
        fss |= set(int(x) for x in re.findall(r'^kernel_rfl fsEq(\d+) ', open(p, encoding='utf-8').read(), re.M))
    for lmod, js in sorted(groups.items()):
        imps = {'LeanVM.Guest.Bridge.WitDefs', 'LeanVM.Guest.Bridge.FnChkLink', f'LeanVM.Guest.Checked.{lmod}', f'LeanVM.Guest.Bridge.ProgAl.Tab{lmod[len("Link"):]}'}  # the tables' entries, not the alignment checks
        imps |= {check_module(ctxs[lk[j][0]][2]) for j in js}
        body = []
        for j in js:
            k, _, hp = lk[j]
            if not pair.windowed(ctxs[k][2]):
                # stated with the function's other checks (`alloc.py`'s `bok`)
                continue
            pe = f'Checked.plumbEq{j}' if hp else f'Bridge.ProgAl.plumbEq{j}'
            fe = f'Checked.fsEq{j}'
            if j not in fss:
                body.append(f'kernel_rfl fsEq{j} : B2C.fsN {j} = Fn.«{k}».fs\n')
                fe = f'fsEq{j}'
            body.append(f'theorem wok{j} : Bridge.WitJ {j} := Bridge.witJ_of Checked.code{j} Checked.core{j} '
                        f'Checked.cert{j} {pe} Bridge.ProgAl.tab{j} rfl {fe} {pair.link_facts(k, ctxs[k][2], ["witOk"])}\n')
        files[os.path.join(OUT, f'{lmod}.lean')] = (
            HEAD(mod=f'LeanVM.Guest.Bridge.WitChk.{lmod}',
                        what=f"The functions of `Checked.{lmod}` pass the witness hints' data check over their alignment's context.")
            + ''.join(f'public import {m}\n' for m in sorted(imps)) + '''meta import LeanVM.Guest.KernelLit

namespace LeanVM.Guest.Bridge.WitChk

open LeanVM.Core LeanVM.Guest

public section

''' + ''.join(body) + '''
end

end LeanVM.Guest.Bridge.WitChk
''')
    step = 256
    parts = [(lo, min(lo + step, n)) for lo in range(1, n, step)]
    thms = ''.join(f'''theorem witJ_{m} : ∀ j, {lo} ≤ j → j < {hi} → Bridge.WitJ j := fun j h1 h2 ↦
  {progal.bisect(list(range(lo, hi + 1)), lambda a, la, lb: f"(at_of_bounds (P := fun j ↦ Bridge.WitJ j) {la} {lb} {pair.by_index(lk, ctxs, lo + a, 'wok', '.2.2.1')})")}

''' for m, (lo, hi) in enumerate(parts))
    top = progal.bisect([lo for lo, _ in parts] + [n], lambda a, la, lb: f'(witJ_{a} j {la} {lb})')
    files[os.path.join(OUT, 'All.lean')] = (
        HEAD(mod='LeanVM.Guest.Bridge.WitChk.All',
                    what="Every compiled function's witness hints pass the data check.")
        + ''.join(f'public import LeanVM.Guest.Bridge.WitChk.{m}\n' for m in sorted(groups)) + f'''
namespace LeanVM.Guest.Bridge.WitChk

open LeanVM.Core LeanVM.Guest

public section

{thms}/-- **Every compiled function's witness hints pass the data check.** -/
theorem witJ_all : ∀ j, 1 ≤ j → j < {n} → Bridge.WitJ j := fun j h1 h2 ↦
  {top}

end

end LeanVM.Guest.Bridge.WitChk
''')
    print(f'bridge-cert: the witness hints of {len(lk)} functions over {len(groups)} link modules')
    return files, set(glob.glob(os.path.join(OUT, '*.lean')))
