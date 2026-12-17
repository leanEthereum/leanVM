"""The computed hints' data check of every compiled function (`LeanVM/Guest/Bridge/PairChk/*.lean`).

Each function's `Bridge.pairChk` over its pack data and its hint-only cells is decided with its other checks: a
window's function's with its witness hints' in one walk (`wit.py`), the others' in `alloc.py`'s modules (by the
trie form `Bridge.pairChkF` when the function looks up many cells, `by_trie`);
per link module of `Guest/Checked`, each function's check over `Bridge.ctxOf` with its advice's entry
(`Bridge.pairJ_of`, reusing the `Checked` and `ProgAl` link equations); and the assembly over every function
(`PairChk/All.lean`). `checks.py` writes them, a link module's checks in one module with the other checks'
(`Bridge/Chk/`).
"""
import functools, os, re, sys, glob
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
sys.path.append(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
import genfiles  # noqa: E402
import data
import progal

BR = os.path.join(data.ROOT, 'Bridge')
OUT = os.path.join(BR, 'PairChk')
HEAD = genfiles.header('bridge-cert/pair.py')


@functools.lru_cache(maxsize=None)
def sliced(ctx_mod):
    """Whether the context module `ctx_mod` is a sliced function's (it states `alignCtxEq`, its cells packed)."""
    if not ctx_mod.endswith('».Ok'):
        return False
    okp = os.path.join(data.LEAN_VM, *[x.strip('«»') for x in ctx_mod.split('.')]) + '.lean'
    return 'theorem alignCtxEq' in open(okp, encoding='utf-8').read()


@functools.lru_cache(maxsize=None)
def windowed(ctx_mod):
    """Whether the context module `ctx_mod` is a window's: a sliced function's, or one of a function with a context of
    its own and more than `windows.BRIDGE_STMTS` top-level statements. Its function's checks are modules of their
    own, by family."""
    if not ctx_mod.endswith('».Ok'):
        return False
    if sliced(ctx_mod):
        return True
    import windows
    k = ctx_mod.split('.AlignCtx.«')[1].split('»')[0]
    return len(data.body_of(data.core_texts()[k])) > windows.BRIDGE_STMTS


def ctx_rw(ctx_mod):
    """A window's step to its kernel form's context: through `alignCtxEq` for a sliced function's."""
    return 'rw [alignCtxEq]\n' if sliced(ctx_mod) else ''


def check_module(ctx_mod):
    """The module of checks for the functions whose context `ctx_mod` holds: a window's in this family's directory,
    the others' in the allocation hints' module, which states each function's checks of the three families in one
    command (`alloc.py`, `Bridge/ChkLit.lean`'s `bridge_chk%`)."""
    fam = 'PairChk' if windowed(ctx_mod) else 'AllocChk'
    if '.Align.«' in ctx_mod:
        return f'LeanVM.Guest.Bridge.{fam}.«' + ctx_mod.split('.Align.«')[1]
    k = ctx_mod.split('.AlignCtx.«')[1].split('»')[0]
    return f'LeanVM.Guest.Bridge.{fam}.«W_{k}»'


def link_facts(k, ctx_mod, facts):
    """Function `k`'s facts a link lemma reads: a window's theorems `facts`, the others' checks together, which the
    lemma's `_fnChk` form reads (`Bridge/FnChkLink.lean`)."""
    return ' '.join(f'Fn.«{k}».{x}' for x in facts) if windowed(ctx_mod) else f'Fn.«{k}».chk.1'


def by_index(lk, ctxs, j, name, part):
    """Function `j`'s check by index: a window's theorem `name{j}`, another's part `part` of its link theorem
    (`alloc.py`'s `bok{j}`)."""
    return f'{name}{j}' if windowed(ctxs[lk[j][0]][2]) else f'AllocChk.bok{j}{part}'


def pack_imports(ctx_mod):
    """The pack modules (bundles, core) the context module `ctx_mod` imports."""
    m = ctx_mod[:-len('.Ok')] + '.Ctx' if ctx_mod.endswith('».Ok') else ctx_mod
    path = os.path.join(data.LEAN_VM, *[x.strip('«»') for x in m.split('.')]) + '.lean'
    return sorted(re.findall(r'^public import (LeanVM\.Guest\.Pack\.\S+)$', open(path, encoding='utf-8').read(), re.M))


def hint_frame(h):
    """`Bridge.hintFrame`: the frame values a computed hint names."""
    st = lambda d: list(d[1]) if d[0] == 'stack' else []
    k = h[0]
    if k == 'bits':
        return [h[1]] + st(h[4])
    if k == 'bitsExp':
        return [h[1]] + st(h[3])
    if k == 'digitsExp':
        return [h[1]] + ([h[6]] if h[6] is not None else []) + st(h[7])
    if k == 'windowsExp':
        return [h[1]] + st(h[5])
    if k == 'limbs':
        return [h[1]] + list(h[2])
    if k == 'log2Ceil':
        return [h[4]] + st(h[1])
    if k == 'inverse':
        return [h[1], h[2]]
    return []


def hint_buf(h):
    """`Bridge.hintBuf`'s pointer: the buffer a computed hint writes, or a `log2Ceil` reads (`[]` if none)."""
    d = {'bits': 4, 'bitsExp': 3, 'digitsExp': 7, 'windowsExp': 5, 'log2Ceil': 1}.get(h[0])
    return [h[d][1]] if d is not None and h[d][0] == 'heap' else []


def hint_atoms(ss):
    """The hint atoms of a body, at any depth."""
    for s in ss:
        if s[0] == 'atom' and s[1] == 'hint':
            yield s[2]
        elif s[0] == 'ite':
            yield from hint_atoms(s[1])
            yield from hint_atoms(s[2])
        elif s[0] == 'match':
            for a in s[1]:
                yield from hint_atoms(a)


# below this many steps of walks the trie gains nothing measurable (`PairChk.P24`), so the check keeps the plain form
TRIE_MIN_WALK = 10 ** 4


def by_trie(k, cores, bund):
    """Whether `k`'s check reads its cells from a trie (`Bridge.pairChkF`): when its lookups' walks of the cell list
    (each to its value's index: the frame values and the buffer pointer, `cellOk`) outweigh packing the list, four
    times its length, and `TRIE_MIN_WALK`."""
    walk = sum(v for h in hint_atoms(data.body_of(cores[k])) if h[0] not in ('witness', 'alloc', 'allocDyn')
               for v in hint_frame(h) + hint_buf(h))
    return walk > max(4 * len(bund[k]['locs']), TRIE_MIN_WALK)


def gen():
    """The files, and the paths this check owns on disk."""
    ctxs, lk = progal.contexts(), progal.links()
    n = max(lk) + 1
    files = {}
    # the checks by index
    groups = {}
    for j in sorted(lk):
        groups.setdefault(lk[j][1], []).append(j)
    fss = set()
    for p in glob.glob(os.path.join(data.ROOT, 'Checked', 'Link*.lean')):
        fss |= set(int(x) for x in re.findall(r'^kernel_rfl fsEq(\d+) ', open(p, encoding='utf-8').read(), re.M))
    for lmod, js in sorted(groups.items()):
        imps = {'LeanVM.Guest.Bridge.PairLink', 'LeanVM.Guest.Bridge.FnChkLink', f'LeanVM.Guest.Checked.{lmod}', f'LeanVM.Guest.Bridge.ProgAl.Tab{lmod[len("Link"):]}'}  # the tables' entries, not the alignment checks
        # a window's computed hints are checked in its witness hints' module (`wit.py`)
        imps |= {check_module(ctxs[lk[j][0]][2]).replace('.PairChk.', '.WitChk.') for j in js}
        body = []
        for j in js:
            k, _, _ = lk[j]
            if not windowed(ctxs[k][2]):
                # stated with the function's other checks (`alloc.py`'s `bok`)
                continue
            fe = f'Checked.fsEq{j}'
            if j not in fss:
                body.append(f'kernel_rfl fsEq{j} : B2C.fsN {j} = Fn.«{k}».fs using Bridge.fsN_of_idx\n')
                fe = f'fsEq{j}'
            body.append(f'''kernel_rfl len{j} : Data.adviceFn{j}.2.1 = Fn.«{k}».code.instructionCount
theorem pok{j} : Bridge.PairJ {j} := Bridge.pairJ_of Checked.code{j} Checked.core{j} Checked.cert{j} Bridge.ProgAl.tab{j} {fe} {link_facts(k, ctxs[k][2], ['pairOk'])} (by decide) len{j}
''')
        files[os.path.join(OUT, f'{lmod}.lean')] = (
            HEAD(mod=f'LeanVM.Guest.Bridge.PairChk.{lmod}',
                        what=f"The functions of `Checked.{lmod}` pass the computed hints' data check over `Bridge.ctxOf`.")
            + ''.join(f'public import {m}\n' for m in sorted(imps)) + '''meta import LeanVM.Guest.KernelLit
import all LeanVM.Guest.Data.Functions
import all Spec.Data.AdviceHints

namespace LeanVM.Guest.Bridge.PairChk

open LeanVM.Core LeanVM.Guest

public section

''' + ''.join(body) + '''
end

end LeanVM.Guest.Bridge.PairChk
''')
    step = 256
    parts = [(lo, min(lo + step, n)) for lo in range(1, n, step)]
    thms = ''.join(f'''theorem pairJ_{m} : ∀ j, {lo} ≤ j → j < {hi} → Bridge.PairJ j := fun j h1 h2 ↦
  {progal.bisect(list(range(lo, hi + 1)), lambda a, la, lb: f"(at_of_bounds (P := fun j ↦ Bridge.PairJ j) {la} {lb} {by_index(lk, ctxs, lo + a, 'pok', '.2.2.2.1')})")}

''' for m, (lo, hi) in enumerate(parts))
    top = progal.bisect([lo for lo, _ in parts] + [n], lambda a, la, lb: f'(pairJ_{a} j {la} {lb})')
    files[os.path.join(OUT, 'All.lean')] = (
        HEAD(mod='LeanVM.Guest.Bridge.PairChk.All',
                    what="Every compiled function's computed hints pass the data check.")
        + ''.join(f'public import LeanVM.Guest.Bridge.PairChk.{m}\n' for m in sorted(groups)) + f'''
namespace LeanVM.Guest.Bridge.PairChk

open LeanVM.Core LeanVM.Guest

public section

{thms}/-- **Every compiled function's computed hints pass the data check.** -/
theorem pairJ_all : ∀ j, 1 ≤ j → j < {n} → Bridge.PairJ j := fun j h1 h2 ↦
  {top}

end

end LeanVM.Guest.Bridge.PairChk
''')
    print(f'bridge-cert: the computed hints of {len(lk)} functions over {len(groups)} link modules')
    return files, set(glob.glob(os.path.join(OUT, '*.lean')))
