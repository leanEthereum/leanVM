"""The contracts' frame cells (`ARG`, `par`), and contract literals for the contracts given by hand (`sigc.py`), in each
function's rule file (`fn/<f>.py`, `CONTRACTS`): by stable name, a contract's fields as `contracts.tsv` writes them
(`route.FIELDS`). The route's checks hold each to the function's heap signature like any other.

A frame cell of a contract or a rule file is the compiled frame's (`sigc.py`), the caller's cell `d` of `.hp 1 d`
too; a heap cell `⟨0, k, [(cell, e), ..]⟩` is `Π [cell]^e · g^k`, a run `⟨cell, lo, hi, S, d⟩` its cells
`·g^(S·i + d)`, `lo <= i < hi`."""

# a frame's first parameter cell (`Compiler.argBase`): parameter `i` is the frame cell `ARG + i`
ARG = 3


def par(o, n):
    """The frame cell `o` as a slot among `n` (the parameters, then the returned words): `o - ARG`, or None."""
    return o - ARG if ARG <= o < ARG + n else None


def cell(k, bs):
    return '⟨0, %d, [%s]⟩' % (k, ', '.join('((.fr %d), %d)' % b for b in bs))


def num(n):
    return '(.num %d)' % n


def ex(o, c=0):
    return '(.ex (.fr %d) %d)' % (o, c)


def run(c, lo, hi, S, d):
    return '⟨%s, %s, %s, %d, %d⟩' % (c, lo, hi, S, d)


def lst(xs):
    return '[%s]' % ', '.join(xs)


def prun(r, offs):
    """A run of pointers, each with the cells at `offs` past it."""
    return '(%s, %s)' % (r, lst(map(str, offs)))


def frame(np, nr):
    """The entry cells and the return cells of a function of `np` parameters and `nr` returned words: the header cells
    `0` and `1` and the parameters' cells, and the returned words' cells."""
    return [0, 1] + list(range(ARG, ARG + np)), list(range(ARG + np, ARG + np + nr))


def sig(np, nr, pre=(), preR=(), term=(), post=(), postR=(), postL=(), preP=(), postP=(), postLP=(), retV=()):
    """The contract of a function of `np` parameters and `nr` returned words."""
    entry, ret = frame(np, nr)
    return ', '.join([lst(map(str, entry)), lst(pre), lst(preR), lst(term), lst(map(str, ret)), lst(post), lst(postR),
                      lst(postL), lst(preP), lst(postP), lst(postLP), lst(retV), '[]', '[]'])


def lt(a, b):
    """A termination fact: index `a` below index `b`."""
    return '(%s, %s)' % (a, b)


# the proof stream, a run `[0, 4096)`: at the parameter in frame cell `o`
def stream(o):
    return run(cell(0, [(o, 1)]), num(0), num(4096), 1, 0)


# the same at the caller's parameter `p` (a stream-cursor loop's, `CoreMode.stLoops`)
def caller_stream(p):
    return run('⟨0, 0, [((.hp 1 %d), 1)]⟩' % (ARG + p), num(0), num(4096), 1, 0)
