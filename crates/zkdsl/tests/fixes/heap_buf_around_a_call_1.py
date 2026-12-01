# A `HeapBuf` around a call in a branch: allocated in the other arm, it stays.
def main():
    public = 1
    f(public[1], public[GEN])
    return


def f(a, s):
    if a == 1:
        b = sq(a)
    else:
        buf = HeapBuf(2)
        buf[1] = a
    return


def sq(x):
    return x * x


@inline
def arm(v, k: Const, c: Const):
    y = v * GEN ** k
    if const(c == 1):
        y = sq(v)
    return y
