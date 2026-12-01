# #904, refused: `fused_match_selector_first` with the argument `second` allocated before the
# selector's `first`, as a fused `match` evaluated them before #904: the relation fails.
def main():
    saved = HeapBuf(1)
    a = arg()
    r = match(log(sel(saved)), range(0, 2), lambda i: f(a, i))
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
