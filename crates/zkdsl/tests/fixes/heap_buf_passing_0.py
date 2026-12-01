# Rejected: `late` would move ahead of `early`, which stays.
def main():
    public = 1
    f(public[1])
    return


def f(a):
    if a == 1:
        early = HeapBuf(2)
        early[1] = a
        b = sq(a)
    late = HeapBuf(2)
    late[1] = a
    return


def sq(x):
    return x * x
