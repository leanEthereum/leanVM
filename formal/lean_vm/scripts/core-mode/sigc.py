"""Each function's contract (`Mode.Sig`'s fields past its entry, as a Lean literal): what its callers are told of
it, the frame cells and heap facts it needs at entry and guarantees at return, as the heap certificates' inference
(`callc.py`, `loopcc.py`) reads it, a contract its heap signature is inferred to meet. A contract is a target of the
inference only: the kernel checks the certificates found (`heapOkC`), not the contracts.

Every function keeps its contract: given by hand in its rule file (`fn/<f>.py`'s `CONTRACTS`, written with
`sigseed.py`'s literals), or else as written in `contracts.tsv` (a line `key<TAB>fields` per function). Its frame
cells are the core IR's calling convention (`layout_ok`): the header cells `0`, `1`, then the parameters, a loop
helper's own frame cell past its returned words (none), the returned words after the parameters. So a function's
contract, and its callers' certificates, change only when its contract does. A function new to the guest, or one whose
parameters or returned words changed, needs one in its rule file or `contracts.tsv`; without one, the script stops and
names it.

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


def main(argv):
    lits, kept = signatures()
    extra = sorted(set(written()) - set(lits))
    if extra:
        raise SystemExit('sigc: contracts of no function of the guest: ' + ', '.join(extra))
    print('contracts: %d functions (%d as written)' % (len(lits), kept))


if __name__ == '__main__':
    main(sys.argv[1:])
