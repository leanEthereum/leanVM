# The reservations of `f` in code order: `x`'s, `y`'s, then `sq`'s frame (the call at depth 0).
def main():
    public = 1
    f(public[1])
    return


def f(a):
    x = HeapBuf(11)
    x[1] = a
    b = sq(a)
    y = HeapBuf(13)
    y[1] = b
    return


def sq(x):
    return x * x
