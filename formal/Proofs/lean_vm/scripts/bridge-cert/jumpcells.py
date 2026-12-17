"""The jump cells' data checks (`LeanVM/Guest/Bridge/JumpCells/*.lean`).

Each function's `Bridge.jcDataD` on its own data is decided by the kernel with its other checks (`alloc.py`'s
`bridge_chk%`; a window's function's with its witness and computed hints', `wit.py`). Here: per link module of
`Guest/Checked` (whose `code`, `core`, `cert`, `plumbEq` and `fsEq` equations it reuses, and `ProgAl`'s table of
hint-only cells), each function's `Bridge.jcData` (`Link*.lean`); the assembly over every function (`All.lean`).
`checks.py` writes them, a link module's checks in one module with the other checks' (`Bridge/Chk/`).
"""
import os, sys, glob, re
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
sys.path.append(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
import genfiles  # noqa: E402
import data
import progal
import pair

BR = os.path.join(data.ROOT, 'Bridge')
OUT = os.path.join(BR, 'JumpCells')
HEAD = genfiles.header('bridge-cert/jumpcells.py')


def fs_eqs():
    """The compiled indices whose `fsEq` a `Checked` link module states."""
    out = set()
    for p in sorted(glob.glob(os.path.join(data.ROOT, 'Checked', 'Link*.lean'))):
        out |= set(int(x) for x in re.findall(r'^kernel_rfl fsEq(\d+) ', open(p, encoding='utf-8').read(), re.M))
    return out


def gen():
    """The files, and the paths this check owns on disk."""
    ctxs, lk, fe = progal.contexts(), progal.links(), fs_eqs()
    n = max(lk) + 1
    files = {}
    links = {}
    for j in sorted(lk):
        links.setdefault(lk[j][1], []).append(j)
    for lmod, js in sorted(links.items()):
        # the alignment tables' entries (`ProgAl/Tab*`), not the alignment checks (`ProgAl/Link*`, the windows)
        imps = {'LeanVM.Guest.Bridge.JumpCellsIdx', f'LeanVM.Guest.Checked.{lmod}',
                f'LeanVM.Guest.Bridge.ProgAl.Tab{lmod[len("Link"):]}'}
        body = []
        for j in js:
            k, _, hp = lk[j]
            if not pair.windowed(ctxs[k][2]):
                # stated with the function's other checks (`alloc.py`'s `bok`)
                continue
            # a window's function's check: with its witness and computed hints' when its cells are packed (`wit.py`),
            # else with its allocation checks (`alloc.py`)
            imps.add(pair.check_module(ctxs[k][2]).replace('.PairChk.', '.WitChk.' if pair.sliced(ctxs[k][2]) else '.AllocChk.'))
            pe, fq = f'Checked.plumbEq{j}', f'Checked.fsEq{j}'
            if not hp:
                body.append(f'kernel_rfl plumbEq{j} : B2C.plumbOf {j} = Fn.«{k}».plumb using Bridge.plumbOf_of_idx\n')
                pe = f'plumbEq{j}'
            if j not in fe:
                body.append(f'kernel_rfl fsEq{j} : B2C.fsN {j} = Fn.«{k}».fs using Bridge.fsN_of_idx\n')
                fq = f'fsEq{j}'
            body.append(f'theorem jc{j} : Bridge.jcData {j} = true := Bridge.jcData_of Checked.code{j} Checked.core{j} '
                        f'Checked.cert{j} {pe} {fq} ProgAl.tab{j} Fn.«{k}».jcOk\n')
        files[os.path.join(OUT, f'{lmod}.lean')] = (
            HEAD(mod=f'LeanVM.Guest.Bridge.JumpCells.{lmod}',
                        what=f"The functions of `Checked.{lmod}` pass the jump cells' check by index.")
            + ''.join(f'public import {m}\n' for m in sorted(imps)) + '''meta import LeanVM.Guest.KernelLit

namespace LeanVM.Guest.Bridge.JumpCells

open LeanVM.Core LeanVM.Guest

public section

''' + ''.join(body) + '''
end

end LeanVM.Guest.Bridge.JumpCells
''')
    step = 256
    parts = [(lo, min(lo + step, n)) for lo in range(1, n, step)]
    thms = ''.join(f'''theorem jcData_{m} : ∀ j, {lo} ≤ j → j < {hi} → Bridge.jcData j = true := fun j h1 h2 ↦
  {progal.bisect(list(range(lo, hi + 1)), lambda a, la, lb: f"(at_of_bounds (P := fun j ↦ Bridge.jcData j = true) {la} {lb} {pair.by_index(lk, ctxs, lo + a, 'jc', '.2.2.2.2')})")}

''' for m, (lo, hi) in enumerate(parts))
    top = progal.bisect([lo for lo, _ in parts] + [n], lambda a, la, lb: f'(jcData_{a} j {la} {lb})')
    files[os.path.join(OUT, 'All.lean')] = (
        HEAD(mod='LeanVM.Guest.Bridge.JumpCells.All', what="Every compiled function passes the jump cells' check.")
        + ''.join(f'public import LeanVM.Guest.Bridge.JumpCells.{m}\n' for m in sorted(links)) + f'''
namespace LeanVM.Guest.Bridge.JumpCells

open LeanVM.Core LeanVM.Guest

public section

{thms}/-- **Every compiled function passes the jump cells' check.** -/
theorem jcData_all : ∀ j, 1 ≤ j → j < {n} → Bridge.jcData j = true := fun j h1 h2 ↦
  {top}

end

end LeanVM.Guest.Bridge.JumpCells
''')
    print(f'bridge-cert: the jump cells of {len(lk)} functions')
    return files, set(glob.glob(os.path.join(OUT, '*.lean')))
