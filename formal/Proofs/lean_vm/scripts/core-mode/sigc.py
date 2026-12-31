"""Each function's contract (`Mode.Sig`'s fields past its entry, as a Lean literal): what its callers are told of
it, the frame cells and heap facts it needs at entry and guarantees at return, as the heap certificates' inference
(`callc.py`, `loopcc.py`) reads it, a contract its heap signature is inferred to meet. A contract is a target of the
inference only: the kernel checks the certificates found (`heapOkC`), not the contracts.

Every function keeps its contract, in one place: given by hand in its rule file (`fn/<f>.py`'s `CONTRACTS`, written
with `sigseed.py`'s literals), or else as written in `contracts.tsv` (a line `key<TAB>fields` per function). A contract
numbers a frame's cells in its own way (`layout`, `layout_ok`), which these scripts and the rule files alone read, and
which is not the compiled frame's layout: the header cells `0`, `1`, then the parameters, the returned words after the
parameters, and for a loop helper one more cell past its returned words (none), its mark (`self`). The certificates
name parameters and returned words, never these cells. So a function's contract, and its callers' certificates, change
only when its contract does. A function new to the guest, or one whose parameters or returned words changed, needs one
in its rule file or `contracts.tsv`; without one, the script stops and names it. The functions carrying the sponge
(their rule files' `SPONGE`) and pointer runs (`PTRS`) get those added to their contracts (`with_sponge`, `with_ptrs`),
each once.

In `contracts.tsv`, a run of three or more list elements that differ only in one number, counting up by one, may be
written `«T|a..b»`: the elements `T` with its `#` as `a`, `a + 1`, ..., `b`, separated by `, ` (`expand`). A contract
written out in full is read as it is; `--compact` rewrites the file with every such run in this form (`compact`).

usage (from formal/Proofs/lean_vm): python3 -I scripts/core-mode/sigc.py [--check | --compact]  (`--check`:
`contracts.tsv` lists the guest's functions, each contract of its layout, and writes nothing; `--compact`: rewrites
`contracts.tsv` in the run form, the contracts unchanged)"""
import os, re, sys
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.setrecursionlimit(100000)
import compiled as C  # noqa: E402
import fnrules  # noqa: E402
SEEDS = fnrules.table('CONTRACTS') or {}
FILE = os.path.join(HERE, 'contracts.tsv')


RUN = re.compile(r'«([^«»|]*)\|(\d+)\.\.(\d+)»')
# a list element: a `⟨…⟩` with `⟨…⟩`s inside it at most one deep
ELEM = re.compile(r'⟨(?:[^⟨⟩]|⟨[^⟨⟩]*⟩)*⟩')
NUM = re.compile(r'\d+')


def expand(text):
    """`text` with each run `«T|a..b»` written out."""
    return RUN.sub(lambda m: ', '.join(m.group(1).replace('#', str(i))
                                       for i in range(int(m.group(2)), int(m.group(3)) + 1)), text)


def compact(text):
    """`text` with each longest run of three or more elements, consecutive in a list, differing only in one number
    that counts up by one, as `«T|a..b»`: `expand` gives `text` back."""
    elems = list(ELEM.finditer(text))
    out, pos, i = [], 0, 0
    while i < len(elems):
        first = elems[i].group()
        nums = list(NUM.finditer(first))
        best = None
        for k, m in enumerate(nums):
            shape = first[:m.start()] + '#' + first[m.end():]
            j = i
            while j + 1 < len(elems) and text[elems[j].end():elems[j + 1].start()] == ', ':
                nxt = elems[j + 1].group()
                ns = list(NUM.finditer(nxt))
                if (len(ns) != len(nums) or nxt[:ns[k].start()] + '#' + nxt[ns[k].end():] != shape or
                        int(ns[k].group()) != int(m.group()) + j + 1 - i):
                    break
                j += 1
            if j - i >= 2 and (best is None or j > best[1]):
                best = (shape, j, int(m.group()))
        if best is None:
            i += 1
            continue
        shape, j, a = best
        out += [text[pos:elems[i].start()], '«%s|%d..%d»' % (shape, a, a + j - i)]
        pos, i = elems[j].end(), j + 1
    return ''.join(out) + text[pos:]


def written():
    """Each function's contract as written in `contracts.tsv`, by key, its runs written out."""
    out = {}
    with open(FILE, encoding='utf-8') as f:
        for line in f:
            k, fields = line.rstrip('\n').split('\t')
            out[k] = expand(fields)
    return out


def write_compact():
    """`contracts.tsv` rewritten with its runs in the form `«T|a..b»`, the contracts unchanged."""
    with open(FILE, encoding='utf-8') as f:
        lines = f.read().split('\n')
    full = [expand(line) for line in lines]
    new = [compact(line) for line in full]
    if any(expand(n) != line for n, line in zip(new, full)):
        raise SystemExit('sigc: a compacted line does not expand back')
    with open(FILE, 'w', encoding='utf-8') as f:
        f.write('\n'.join(new))


def layout(k, D=None):
    """The contract's cells of `k`, in the contracts' numbering: its entry cells, a loop helper's mark, its returned
    words' cells; `D` the core IR's parse (`coreir.load()`, read again when not given)."""
    if D is None:
        import coreir
        D = coreir.load()
    params, body = D['core'][k]
    rets = next((s[1] for s in body if s[0] == 'ret'), [])
    np, nr = len(params), len(rets)
    loop = len(body) >= 2 and body[-1] == ('ret', []) and body[-2][0] == 'callIf' and D['stable'].get(body[-2][2]) == k
    return [0, 1] + list(range(2, 2 + np)), (2 + np + nr if loop else None), list(range(2 + np, 2 + np + nr))


def layout_ok(fields, fsig):
    """The contract's entry cells, self cell and return cells are `layout`'s (`fsig`)."""
    parts = C.split_top(fields)
    ent, slf, ret = C.parse(parts[0]), C.parse(parts[1]), C.parse(parts[5])
    return ent == fsig[0] and ret == fsig[2] and slf == (('id', 'none') if fsig[1] is None else ('some', fsig[1]))


def signatures():
    """Each function's contract's fields past its entry, by key, and how many were kept as written."""
    import coreir
    D = coreir.load()
    old = written()
    out, kept, need = {}, 0, []
    stale = sorted(set(old) - set(D['core']))
    if stale:
        raise SystemExit('sigc: contracts.tsv holds contracts of functions the guest does not have: ' +
                         ', '.join(stale))
    twice = sorted(set(old) & set(SEEDS))
    if twice:
        raise SystemExit('sigc: contracts.tsv holds contracts of functions whose rule file gives one: ' +
                         ', '.join(twice))
    for k in sorted(D['core']):
        if k in SEEDS:
            out[k] = ' '.join(SEEDS[k].split())
        elif k in old and layout_ok(old[k], layout(k, D)):
            out[k] = old[k]
            kept += 1
        else:
            need.append(k)
    if need:
        raise SystemExit('sigc: no contract of its layout in contracts.tsv or its rule file (fn/<f>.py CONTRACTS) '
                         'for: ' + ', '.join(need))
    for k in out:
        sp = SPONGE.get(k)
        if sp is not None:
            out[k] = with_sponge(out[k], sp, layout(k, D)[2])
        pp = PTRS.get(k)
        if pp is not None:
            out[k] = with_ptrs(out[k], pp)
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


def main(argv):
    if '--compact' in argv:
        write_compact()
        return
    lits, kept = signatures()
    extra = sorted(set(written()) - set(lits))
    if extra:
        raise SystemExit('sigc: contracts of no function of the guest: ' + ', '.join(extra))
    print('contracts: %d functions (%d as written)' % (len(lits), kept))


if __name__ == '__main__':
    main(sys.argv[1:])
