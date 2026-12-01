# #904, unfused: a `match` whose arms differ runs its selector first. `sel(saved)` allocates `first` and stores it at
# `saved[1]`, then selects arm 1; `arg()` allocates `second`, the arms' argument; arm `i` returns
# `second * g^(10 i)`. So `r == saved[1] * g^11` holds only when `first` is allocated before
# `second` and arm 1 runs.
def main():
    saved = HeapBuf(1)
    r = match(log(sel(saved)), range(0, 1), lambda i: f(arg(), i), range(1, 2), lambda i: f(arg() * 1, i))
    assert r == saved[1] * GEN ** 11
    return


@inline
def sel(saved):
    first = HeapBuf(1)
    saved[1] = first
    return GEN


@inline
def arg():
    second = HeapBuf(1)
    return second


def f(p, i: Const):
    return p * GEN ** (10 * i)
