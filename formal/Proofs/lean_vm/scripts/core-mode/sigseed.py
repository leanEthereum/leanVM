"""Contract literals for the contracts given by hand (`sigc.py`), in each function's rule file (`fn/<f>.py`,
`CONTRACTS`): by stable name, the literal fields of `Fn.«k».csig : Mode.Sig` past its entry, as `contracts.tsv` writes
them (entry cells, self cell, pre, preR, term, return cells, post, postR, postL, preP, postP, postLP, retV, postT,
postC). The route's checks hold each to the function's heap signature like any other.

A function's parameter `i` is its frame cell `2 + i` in the contracts' numbering (`sigc.py`), where every frame cell
of a contract or a rule file is counted, the caller's cell `d` of `.hp 1 d` too; a heap cell `⟨0, k, [(cell, e), ..]⟩` is `Π [cell]^e · g^k`, a run
`⟨cell, lo, hi, S, d⟩` its cells `·g^(S·i + d)`, `lo <= i < hi`."""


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


def sig(entry, self_, ret, pre=(), preR=(), term=(), post=(), postR=(), postL=(), preP=(), postP=(), postLP=(),
        retV=()):
    return ', '.join([lst(map(str, entry)), 'none' if self_ is None else '(some %d)' % self_, lst(pre), lst(preR),
                      lst(term), lst(map(str, ret)), lst(post), lst(postR), lst(postL), lst(preP), lst(postP),
                      lst(postLP), lst(retV), '[]', '[]'])


def lt(a, b):
    """A termination fact: index `a` below index `b`."""
    return '(%s, %s)' % (a, b)


# the proof stream, a parameter's run `[0, 4096)`
def stream(o):
    return run(cell(0, [(o, 1)]), num(0), num(4096), 1, 0)
