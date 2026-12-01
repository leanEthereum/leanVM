"""Each function's own table of the powers of `g` its constants name (`CoreMode/Pows/`, by groups of packs), and the
guest's (`CoreMode/Pows/Global.lean`).

For every function, in the pack holding its core, `Fn.«k».pows` holds the pairs `(k, e)`, `K.ofBits k = g^e`,
`e < 2^20` (`compiled.fn_pows`), whose `k` is a constant of its core, as a search tree; `Fn.«k».pows_ok` checks them in
the kernel. The heap checks take this table, so they read no other function's constants. `CoreMode.powTree` holds every
function's pairs, `powTree_ok` its check.

usage (from formal/lean_vm): python3 -I scripts/core-mode/pows.py [--check]
"""
import sys, os, glob
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.path.append(os.path.join(HERE, '..'))
import genfiles  # noqa: E402
import compiled as C  # noqa: E402

LV = os.path.normpath(os.path.join(HERE, '..', '..'))
GUEST = os.path.join(LV, 'LeanVM', 'Guest')
OUT = os.path.join(GUEST, 'CoreMode', 'Pows')
HEAD = 'public import LeanVM.Guest.CoreMode.HeapBase\n'


def tree(pairs):
    """A balanced search tree by `k`."""
    if not pairs:
        return '.leaf'
    m = len(pairs) // 2
    k, e = pairs[m]
    return f'(.node {k} {e} {tree(pairs[:m])} {tree(pairs[m + 1:])})'


def main(check=False):
    fns, home = C.fn_pows()
    packs = {}
    for k, pack in home.items():
        packs.setdefault(pack, []).append(k)
    want = {}
    for pack, ks in sorted(packs.items()):
        out = [genfiles.header('core-mode/pows.py')(f'LeanVM.Guest.CoreMode.Pows.«{pack}»',
                                                    'The powers of `g` each function of the pack names.') + HEAD]
        out.append('\n/-! Each function\'s powers of `g` its constants name (`pows`), checked in the kernel (`pows_ok`). -/\n\n'
                   'namespace LeanVM.Guest\n\n@[expose] public section\n\n')
        for k in sorted(ks):
            out.append(f'noncomputable def Fn.«{k}».pows : Exec.PowTree := {tree(sorted(fns[k].items()))}\n'
                       f'theorem Fn.«{k}».pows_ok : pows.OkW := Exec.PowTree.okW_of_okWB (by decide +kernel)\n')
        out.append('\nend\n\nend LeanVM.Guest\n')
        want[os.path.join(OUT, pack + '.lean')] = ''.join(out)
    want = genfiles.group_packs(want, OUT, 'CoreMode.Pows', genfiles.header('core-mode/pows.py'),
                                'The powers of `g` each function of the packs names.')
    g = sorted(C.pows().items())
    want[os.path.join(OUT, 'Global.lean')] = (
        genfiles.header('core-mode/pows.py')('LeanVM.Guest.CoreMode.Pows.Global',
                                            'The powers of `g` the guest\'s constants name.') + HEAD +
        '\nnamespace LeanVM.Guest.CoreMode\n\n@[expose] public section\n\n'
        '/-- The powers of `g` the guest\'s constants name, `(k, e)` with `K.ofBits k = g^e`. -/\n'
        f'noncomputable def powTree : Exec.PowTree := {tree(g)}\n\n'
        'theorem powTree_ok : powTree.OkW := Exec.PowTree.okW_of_okWB (by decide +kernel)\n\n'
        'theorem powTree_ok\' : powTree.Ok := Exec.PowTree.ok_of_okW powTree_ok\n\n'
        'end\n\nend LeanVM.Guest.CoreMode\n')
    stale = genfiles.sync(want, glob.glob(os.path.join(OUT, '*.lean')), check)
    genfiles.fail_if_stale(stale, check)
    print('pows: %d packs in %d modules, %d functions, %d powers' % (len(packs), len(want), len(home), len(g)))


if __name__ == '__main__':
    main('--check' in sys.argv)
