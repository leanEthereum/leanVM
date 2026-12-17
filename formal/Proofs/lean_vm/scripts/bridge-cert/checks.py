"""The hint bridge's per-function checks: the jump cells' (`jumpcells.py`), the computed hints' (`pair.py`), the witness
hints' (`wit.py`) and the allocation hints' (`alloc.py`), each with its link modules and assembly. A link module's
checks of the four are one module (`LeanVM/Guest/Bridge/Chk/Link*.lean`), so that it pays its imports once. Run after
`progal.py`; `--check` writes nothing and fails when a file is stale.

    python3 -I scripts/bridge-cert/checks.py [--check]
"""
import os, re, sys, glob
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
sys.path.append(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
import genfiles  # noqa: E402
import data
import jumpcells, pair, wit, alloc

BR = os.path.join(data.ROOT, 'Bridge')
OUT = os.path.join(BR, 'Chk')
# each check's directory, the allocation checks' first: their link theorems are the others' (`bok`)
KINDS = ((alloc, 'AllocChk'), (jumpcells, 'JumpCells'), (pair, 'PairChk'), (wit, 'WitChk'))


def run(check):
    files, existing = {}, set(glob.glob(os.path.join(OUT, '*.lean')))
    for m, _ in KINDS:
        fs, ex = m.gen()
        files.update(fs)
        existing |= ex
    groups = {}
    for _, d in KINDS:
        for p in sorted(files):
            name = os.path.basename(p)[:-len('.lean')]
            if os.path.dirname(p) != os.path.join(BR, d) or not re.fullmatch(r'Link\d+', name):
                continue
            mod, what = f'LeanVM.Guest.Bridge.Chk.{name}', f"The bridge's checks of the functions of `Checked.{name}`."
            groups.setdefault(os.path.join(OUT, name + '.lean'), (mod, what, []))[2].append(p)
    files = data.sequential(genfiles.merge(files, groups, genfiles.header('bridge-cert/checks.py')))
    stale = genfiles.sync(files, existing, check)
    print(f'bridge-cert: {len(groups)} modules of checks merged')
    genfiles.fail_if_stale(stale, check, data.LEAN_VM)


if __name__ == '__main__':
    run('--check' in sys.argv[1:])
