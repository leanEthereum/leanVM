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

usage (from formal/lean_vm): python3 -I scripts/core-mode/sigc.py [--check]  (`--check`: `contracts.tsv` lists the
guest's functions, each contract of its layout; writes nothing either way)"""
import os, sys
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.setrecursionlimit(100000)
import compiled as C  # noqa: E402
import fnrules  # noqa: E402
SEEDS = fnrules.table('CONTRACTS') or {}
FILE = os.path.join(HERE, 'contracts.tsv')


def written():
    """Each function's contract as written in `contracts.tsv`, by key."""
    out = {}
    with open(FILE, encoding='utf-8') as f:
        for line in f:
            k, fields = line.rstrip('\n').split('\t')
            out[k] = fields
    return out


def layout(k):
    """The core IR's frame cells of `k`: its entry cells, a loop helper's own frame cell, its returned words' cells."""
    import coreir
    D = coreir.load()
    params, body = D['core'][k]
    rets = next((s[1] for s in body if s[0] == 'ret'), [])
    np, nr = len(params), len(rets)
    loop = len(body) >= 2 and body[-1] == ('ret', []) and body[-2][0] == 'callIf' and D['stable'].get(body[-2][2]) == k
    return [0, 1] + list(range(2, 2 + np)), (2 + np + nr if loop else None), list(range(2 + np, 2 + np + nr))


def layout_ok(fields, fsig):
    """The contract's entry cells, self cell and return cells are the core IR's calling convention's."""
    parts = C.split_top(fields)
    ent, slf, ret = C.parse(parts[0]), C.parse(parts[1]), C.parse(parts[5])
    return ent == fsig[0] and ret == fsig[2] and slf == (('id', 'none') if fsig[1] is None else ('some', fsig[1]))


def signatures():
    """Each function's contract's fields past its entry, by key, and how many were kept as written."""
    import coreir
    old = written()
    out, kept, need = {}, 0, []
    for k in sorted(coreir.load()['core']):
        if k in SEEDS:
            out[k] = ' '.join(SEEDS[k].split())
        elif k in old and layout_ok(old[k], layout(k)):
            out[k] = old[k]
            kept += 1
        else:
            need.append(k)
    if need:
        raise SystemExit('sigc: no contract of its layout in contracts.tsv or its rule file (fn/<f>.py CONTRACTS) for: ' +
                         ', '.join(need))
    return out, kept


def files(lits):
    out = {}
    D = C.code()
    for p, names in sorted(C.packs().items()):
        sec = '\n\nnamespace LeanVM.Guest\n\n@[expose] public section\n\n'
        body = [SIG_HEAD % ('LeanVM.Guest.CoreMode.Sig.«%s»' % p),
                'public import LeanVM.Guest.Mode.Abs\npublic import LeanVM.Guest.CoreMode.GlueE.«%s»\n' % p, sec]
        glue = [header('LeanVM.Guest.CoreMode.GlueE.«%s»' % p, 'The entry pc of each compiled function of the pack.'),
                'namespace LeanVM.Guest\n\n@[expose] public section\n\n']
        for n in sorted(names, key=lambda n: D['fns'][n]['ns']):
            k = D['fns'][n]['ns']
            body.append('noncomputable def Fn.«%s».csig : Mode.Sig :=\n  ⟨Fn.«%s».entry, %s⟩\n' % (k, k, lits[n]))
            glue.append('abbrev Fn.«%s».entry : Nat := %d\n' % (k, D['fns'][n]['entry']))
        body.append('\nend\n\nend LeanVM.Guest\n'); glue.append('\nend\n\nend LeanVM.Guest\n')
        out[os.path.join(OUT, '%s.lean' % p)] = C.wrap(''.join(body))
        out[os.path.join(GLUE, '%s.lean' % p)] = ''.join(glue)
    out = genfiles.group_packs(out, GLUE, 'CoreMode.GlueE', header,
                               'The entry pc of each compiled function of the packs.')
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
    lits, kept = signatures(fresh)
    want = files(lits)
    want.update(glue_g())
    check = '--check' in argv
    have = glob.glob(os.path.join(OUT, '*.lean')) + glob.glob(os.path.join(GLUE, '*.lean'))
    stale = genfiles.sync(want, have, check)
    genfiles.fail_if_stale(stale, check)
    print('signatures: %d functions (%d kept as written), %d modules' % (len(lits), kept, len(want) // 2))


if __name__ == '__main__':
    main(sys.argv[1:])
