"""Writes `LeanVM/Guest/CoreMode/Sig/<group>.lean`, by groups of packs (`genfiles.pack_module`): each function's
signature (`Fn.«k».csig : Mode.Sig`), what its callers are told of it: its entry, the frame cells and heap facts it
needs at entry and guarantees at return; and the glue `LeanVM/Guest/CoreMode/GlueE/<group>.lean`: each function's
entry pc (`Fn.«k».entry`), the only place the core route's data names it.

Every function keeps its signature: its contract, given by hand in its rule file (`fn/<f>.py`'s `CONTRACTS`, written
with `sigseed.py`'s literals), or else as written (`CoreMode/Sig/`), which the core route's checks hold to
its heap signature (`CoreMode.ownOk`, `fitB`), its frame cells checked against the frame layout (`compiled.fsig`). So a
function's signature, and its callers' certificates, change only when its contract does. A function new to the guest,
one whose frame layout changed, or one named by `--fresh` needs one in its rule file; without one there, the script
stops and names it.

usage (from formal/Proofs/lean_vm): python3 -I scripts/core-mode/sigc.py [--check] [--fresh NAME,..]"""
import os, re, sys, glob
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.path.append(os.path.join(HERE, '..'))
import genfiles  # noqa: E402
sys.setrecursionlimit(100000)
import compiled as C  # noqa: E402
import fnrules  # noqa: E402
SEEDS = fnrules.table('CONTRACTS') or {}

ROOT = C.ROOT
OUT = os.path.join(ROOT, 'CoreMode', 'Sig')
GLUE = os.path.join(ROOT, 'CoreMode', 'GlueE')
# `def Fn.«k».csig : Mode.Sig := ⟨Fn.«k».entry, ..⟩` up to the next declaration or the section's end
CSIG = re.compile(r'noncomputable def Fn\.«([^»]+)»\.csig\s*:\s*Mode\.Sig\s*:=\s*⟨Fn\.«[^»]+»\.entry, (.*?)⟩\n(?=noncomputable|\nend)',
                  re.S)


header = genfiles.header('core-mode/sigc.py')


SIG_HEAD = ('/-\n  %s\n\n  What a caller knows of compiled functions: their contracts, the source of their\n'
            '  signatures. `scripts/core-mode/sigc.py` rewrites this file keeping each contract as\n'
            '  written, or a function\'s rule file\'s (`fn/<f>.py` `CONTRACTS`) in its place, and\n'
            '  stops on a function with neither.\n-/\n\nmodule\n\n')


def written():
    """Each function's signature as written, the literal's fields past its entry, by key."""
    out = {}
    for f in glob.glob(os.path.join(OUT, '*.lean')):
        for m in CSIG.finditer(open(f, encoding='utf-8').read()):
            out[m.group(1)] = ' '.join(m.group(2).split())
    return out


def layout_ok(fields, fsig):
    """The written signature's entry cells, self cell and return cells are the frame layout's."""
    parts = C.split_top(fields)
    ent, slf, ret = C.parse(parts[0]), C.parse(parts[1]), C.parse(parts[5])
    return ent == fsig[0] and ret == fsig[2] and slf == (('id', 'none') if fsig[1] is None else ('some', fsig[1]))


def signatures(fresh=()):
    """Each function's signature's fields past its entry, by compiled name, and how many were kept."""
    D = C.code()
    old = written()
    out, kept, need = {}, 0, []
    for n, f in D['fns'].items():
        k = f['ns']
        if k in SEEDS:
            # a contract given by hand (its rule file's)
            out[n] = ' '.join(SEEDS[k].split())
        elif k in old and k not in fresh and layout_ok(old[k], D['fsig'][f['entry']]):
            out[n] = old[k]
            kept += 1
        else:
            need.append(k)
    if need:
        genfiles.keep_going('sigc: no contract written or in its rule file (fn/<f>.py CONTRACTS) for: '
                            + ', '.join(sorted(need)))
        # left as written, or with the frame layout's cells alone: its proofs fail until its contract is given
        nf = len(C.split_top(next(iter(old.values()))))
        for n, f in D['fns'].items():
            if f['ns'] in need:
                if f['ns'] in old:
                    out[n] = old[f['ns']]
                else:
                    e, sf, r = D['fsig'][f['entry']]
                    lst = lambda xs: '[' + ', '.join(str(x) for x in xs) + ']'
                    out[n] = ', '.join([lst(e), 'none' if sf is None else '(some %d)' % sf, '[]', '[]', '[]', lst(r)]
                                       + ['[]'] * (nf - 6))
    for n, f in D['fns'].items():
        sp = SPONGE.get(f['ns'])
        if sp is not None:
            out[n] = with_sponge(out[n], sp, D['fsig'][f['entry']][2])
        pp = PTRS.get(f['ns'])
        if pp is not None:
            out[n] = with_ptrs(out[n], pp)
    return out, kept


# the sponge's cells a permutation keeps (`fs_ptr`: the cells from `8` on of a `KECCAK_STATE`-cell state)
SPONGE_CELLS = range(8, fnrules.guest_const('KECCAK_STATE'))
# each function carrying the sponge: the parameter holding a pointer to the sponge at entry and the return giving one,
# each `None` where it has none (its rule file's `SPONGE`)
SPONGE = fnrules.table('SPONGE') or {}


def with_sponge(fields, sp, rets):
    """The signature's fields with the sponge's cells (`SPONGE_CELLS`) past the pointer parameter `sp[0]` among its
    entry cells (`pre`) and past the pointer return `sp[1]` among its guarantees (`post`), each once."""
    parts = C.split_top(fields)
    for i, cell in ((2, sp[0] is not None and 2 + sp[0]), (6, sp[1] is not None and rets[sp[1]])):
        if cell is False:
            continue
        new = ['⟨0, %d, [((.fr %d), 1)]⟩' % (k, cell) for k in SPONGE_CELLS]
        new = [c for c in new if c not in parts[i]]
        if new:
            parts[i] = ('(List.flatten [%s, [%s]])' % (parts[i], ', '.join(new)) if parts[i] != '[]' else
                        '[%s]' % ', '.join(new))
    return ', '.join(parts)


# each function's pointer runs, added to its signature as written (its rule file's `PTRS`: `(preP, postP)` or, a loop's,
# `(preP, postP, postLP)`, lists of `sigseed.prun` literals), each entry one's run among its entry runs
PTRS = fnrules.table('PTRS') or {}


def with_ptrs(fields, pp):
    """The signature's fields with the pointer runs `pp` added (`PTRS`; `preP`'s runs to `preR` too), each once."""
    parts = C.split_top(fields)
    runs = [p[1:p.rindex(', [')] for p in pp[0]]
    for i, new in zip((3, 9, 10, 11), (runs,) + tuple(pp)):
        new = [x for x in new if x not in parts[i]]
        if new:
            parts[i] = ('(List.flatten [%s, [%s]])' % (parts[i], ', '.join(new)) if parts[i] != '[]' else
                        '[%s]' % ', '.join(new))
    return ', '.join(parts)


def glue_files():
    """Each pack's entries (`CoreMode/GlueE`), which depend on no contract."""
    out = {}
    D = C.code()
    for p, names in sorted(C.packs().items()):
        glue = [header('LeanVM.Guest.CoreMode.GlueE.«%s»' % p, 'The entry pc of each compiled function of the pack.'),
                'namespace LeanVM.Guest\n\n@[expose] public section\n\n']
        for n in sorted(names, key=lambda n: D['fns'][n]['ns']):
            glue.append('abbrev Fn.«%s».entry : Nat := %d\n' % (D['fns'][n]['ns'], D['fns'][n]['entry']))
        glue.append('\nend\n\nend LeanVM.Guest\n')
        out[os.path.join(GLUE, '%s.lean' % p)] = ''.join(glue)
    return genfiles.group_packs(out, GLUE, 'CoreMode.GlueE', header,
                               'The entry pc of each compiled function of the packs.')


def files(lits):
    """Each pack's signatures (`CoreMode/Sig`)."""
    out = {}
    D = C.code()
    for p, names in sorted(C.packs().items()):
        sec = '\n\nnamespace LeanVM.Guest\n\n@[expose] public section\n\n'
        body = [SIG_HEAD % ('LeanVM.Guest.CoreMode.Sig.«%s»' % p),
                'public import LeanVM.Guest.Mode.Abs\npublic import %s\n' % genfiles.pack_module('CoreMode.GlueE', p),
                sec]
        for n in sorted(names, key=lambda n: D['fns'][n]['ns']):
            k = D['fns'][n]['ns']
            body.append('noncomputable def Fn.«%s».csig : Mode.Sig :=\n  ⟨Fn.«%s».entry, %s⟩\n' % (k, k, lits[n]))
        body.append('\nend\n\nend LeanVM.Guest\n')
        out[os.path.join(OUT, '%s.lean' % p)] = C.wrap(''.join(body))
    return genfiles.group_packs(out, OUT, 'CoreMode.Sig', lambda mod, _: SIG_HEAD % mod, '')


def glue_g():
    """`CoreMode/GlueG.lean`: the program's constants the core route's certificates name."""
    return {os.path.join(ROOT, 'CoreMode', 'GlueG.lean'): (
        header('LeanVM.Guest.CoreMode.GlueG', 'The program\'s constants the core route\'s certificates name.') +
        'namespace LeanVM.Guest.CoreMode\n\n@[expose] public section\n\n'
        '/-- The jump table\'s first cell, `main`\'s frame size. -/\nabbrev jtLo : Nat := %d\n\n'
        '/-- The jump table\'s end. -/\nabbrev jtHi : Nat := %d\n\n'
        '/-- The halting pc, the program\'s last. -/\nabbrev haltPc : Nat := %d\n\n'
        'end\n\nend LeanVM.Guest.CoreMode\n' % (C.code()['jt_lo'], C.code()['jt_hi'], C.code()['halt']))}


def main(argv):
    fresh = set(argv[argv.index('--fresh') + 1].split(',')) if '--fresh' in argv else set()
    check = '--check' in argv
    # the entries first: they depend on no contract, and the certificates' modules read them
    glue = glue_files()
    glue.update(glue_g())
    stale = genfiles.sync(glue, glob.glob(os.path.join(GLUE, '*.lean')), check)
    lits, kept = signatures(fresh)
    want = files(lits)
    stale += genfiles.sync(want, glob.glob(os.path.join(OUT, '*.lean')), check)
    genfiles.fail_if_stale(stale, check)
    print('signatures: %d functions (%d kept as written), %d modules' % (len(lits), kept, len(want)))


if __name__ == '__main__':
    main(sys.argv[1:])
