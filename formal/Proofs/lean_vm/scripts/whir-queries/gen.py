"""Generate the WHIR queries' per-specialization Lean lists from the regenerated guest data.

  python3 -I gen.py LEAN_VM specs    the specializations, one per line
"""
import os, re, sys
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
import coredata
D = os.path.join(sys.argv[1], 'LeanVM') + '/' + 'Guest/Data/'
# Each function's stable name and compiled name, by core index (`Data/NameStrings.lean`, `guest-core`; its
# `FnId`, by which the core IR calls it, is one past): a loop's stable name is its caller's and its rank.
pairs, _ = coredata.name_strings(D)
names = [c for _, c in pairs]
fns = {c: j for j, c in enumerate(names)}   # name -> core index
stable = {c: s for s, c in pairs}
bodies = {}  # coreN -> namespace text
for t in coredata.legacy_texts(D):
    for m in re.finditer(r'^namespace (core\d+)\n(.*?)^end \1$', t, re.M | re.S):
        bodies[m.group(1)] = m.group(2)

def dispatch_names(stmt):
    """The callees' names of a `dispatch` statement's text (the core IR lists them by `FnId`)."""
    m = re.match(r'\s*\.dispatch \(\.n \d+\) (\[[\d, ]*\]|\((?:\d+ :: \s*)+\[\]\))', stmt)
    return [names[int(f) - 1] for f in re.findall(r'\d+', m.group(1))] if m else []


def key_of(name):
    """A compiled name's stable name, the key of its namespace `Fn.«key»` and of its pack."""
    return stable.get(name, name)


def core_module(name):
    """The core module holding function `name` (`Guest/Pack`)."""
    return coredata.fn_module(D, key_of(name))


def chunk_of(name, n):
    """The chunk of `n` that function `name`'s pack falls in: `k % n` for pack `P{k}`, so a pack's
    functions share a chunk and an edit of one pack rebuilds one chunk's checks."""
    import packs
    return packs.pack_of(key_of(name)) % n


def pack_imports(names):
    """The core modules of `names`, once each, as `public import` lines."""
    return ''.join(dict.fromkeys(f'public import {core_module(n)}\n' for n in names))


def wrap(text, width=100):
    """Break each line longer than `width` at spaces, greedily, continuing 4 deeper; `fn% «…»` and the like
    stay whole."""
    out = []
    for line in text.split('\n'):
        if len(line) <= width or '--' in line:
            out.append(line)
            continue
        ind = len(line) - len(line.lstrip(' '))
        toks = []
        for t in line[ind:].split(' '):
            if toks and toks[-1].endswith('%'):
                toks[-1] += ' ' + t
            else:
                toks.append(t)
        cur = ' ' * ind + toks[0]
        for t in toks[1:]:
            if len(cur) + 1 + len(t) > width:
                out.append(cur)
                cur = ' ' * (ind + 4) + t
            else:
                cur += ' ' + t
        out.append(cur)
    return '\n'.join(out)


def shape(d):
    """A specialization's `OqShape` literal."""
    return '⟨%d, %d, %d, %d⟩' % (d['base'], d['folds'], d['leaf'], d['pd'])


def oq_specs():
    """`opening_queries`' specializations `opening_queries__L{base}_L{folds}_L{leaf}_L{pd}`, in the core IR's order:
    each with its loop helper and, at level 0 (`base = 1`), `opening_first__L{folds}_L{leaf}_L{pd}`, which opens its
    odd first position (`first`, else `None`)."""
    out = []
    for name, i in fns.items():
        if not name.startswith('opening_queries__L'):
            continue
        base, folds, leaf, pd = [int(x) for x in name[len('opening_queries__L'):].split('_L')]
        b = bodies['core%d' % i]
        loop = next(n for n in (names[int(f) - 1] for f in re.findall(r'callIf \(\.n \d+\) (\d+) ', b))
                    if n.startswith('__loop'))
        first = 'opening_first__L%d_L%d_L%d' % (folds, leaf, pd) if base == 1 else None
        assert first is None or first in fns, first
        out.append(dict(name=name, idx=i, loop=loop, loopidx=fns[loop], first=first, base=base, folds=folds,
                        leaf=leaf, pd=pd))
    out.sort(key=lambda d: d['idx'])
    return out

L0_FOLDS, L0_ZEROS = 6, 32   # level 0's fold rounds and `ZERO_LANES_CAP` (`LeanVM/Guest/Program/Config.lean`)


def l0_specs(fam):
    """`level0_row`'s (`fam = 'row'`) or `level0_rows`' specializations' names, by their count of zero lanes."""
    out = ['level0_%s__L%d_L%d' % (fam, L0_FOLDS, z) for z in range(L0_ZEROS)]
    have = sorted(n for n in fns if n.startswith('level0_%s__L' % fam))
    assert have == sorted(out), have
    return out


if __name__ == '__main__':
    if sys.argv[2] == 'specs':
        for d in oq_specs():
            print(d)
