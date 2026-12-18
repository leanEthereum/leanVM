"""Each function's own table of the powers of `g` its constants name (`CoreMode/Pows/`, by groups of packs), read off
its core IR (`compiled.fn_pows`).

For every function, in the pack holding its core, `Fn.«k».pows` holds the pairs `(k, e)`, `K.ofBits k = g^e`,
`e < 2^20` (`compiled.fn_pows`), whose `k` is a constant of its core, as a search tree; `Fn.«k».pows_ok` checks them in
the kernel. The heap checks take this table, so they read no other function's constants.

usage (from formal/Proofs/lean_vm): python3 -I scripts/core-mode/pows.py [--check]
"""
import sys, os, re, glob
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.path.append(os.path.join(HERE, '..'))
import genfiles  # noqa: E402
import compiled as C  # noqa: E402

LV = os.path.normpath(os.path.join(HERE, '..', '..'))
GUEST = os.path.join(LV, 'LeanVM', 'Guest')
OUT = os.path.join(GUEST, 'CoreMode', 'Pows')

SET = re.compile(r'\(\.set \d+ (\d+) 0 0\)')  # read by `frame_gen.py`
WORD = re.compile(r'\(word (\d+) 0\)')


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
                                                    'The powers of `g` each function of the pack names.') +
               f'public import LeanVM.Guest.PowTree\n']
        out.append('\n/-! Each function\'s powers of `g` its constants name (`pows`), checked in the kernel (`pows_ok`). -/\n\n'
                   'namespace LeanVM.Guest\n\n@[expose] public section\n\n')
        for k in sorted(ks):
            pairs = sorted(fns[k].items())
            out.append(f'noncomputable def Fn.«{k}».pows : Exec.PowTree := {tree(pairs)}\n'
                       f'theorem Fn.«{k}».pows_ok : pows.OkW := Exec.PowTree.okW_of_okMB (by decide +kernel)\n')
        out.append('\nend\n\nend LeanVM.Guest\n')
        want[os.path.join(OUT, pack + '.lean')] = ''.join(out)
    want = genfiles.group_packs(want, OUT, 'CoreMode.Pows', genfiles.header('core-mode/pows.py'),
                                'The powers of `g` each function of the packs names.')
    stale = genfiles.sync(want, glob.glob(os.path.join(OUT, '*.lean')), check)
    genfiles.fail_if_stale(stale, check)
    print('pows: %d packs in %d modules, %d functions' % (len(packs), len(want), len(home)))


if __name__ == '__main__':
    main('--check' in sys.argv)
