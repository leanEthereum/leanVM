# The reservations of `f` in code order: `x`'s, `y`'s, then `sq`'s frame (the call in a branch).
def main():
    public = 1
    f(public[1])
    return


def f(a):
    x = HeapBuf(11)
    x[1] = a
    if a == 1:
        b = sq(a)
    y = HeapBuf(13)
    y[1] = a
    return


def sq(x):
    return x * x
