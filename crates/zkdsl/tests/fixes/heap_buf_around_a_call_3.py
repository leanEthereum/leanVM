# A `HeapBuf` around a call in a branch: sized by `n`, which every arm of a `match` writes, after `b = sq(a)`, it moves before the call.
def main():
    public = 1
    f(public[1], public[GEN])
    return


def f(a, s):
    n = match(log(s), range(0, 2), lambda j: arm(GEN, j + 1, 0))
    b = sq(a)
    buf = HeapBuf(n)
    buf[1] = b
    return


def sq(x):
    return x * x


@inline
def arm(v, k: Const, c: Const):
    y = v * GEN ** k
    if const(c == 1):
        y = sq(v)
    return y
